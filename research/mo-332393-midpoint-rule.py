"""A finite midpoint rule for the MO 332393 Gaussian matrix ratio

Consider E[zz*/w], with w = 1 + z*Qz and standard complex Gaussian z.
The accompanying Lean certificate gives a two-real-variable determinant
integral and quantifies regularization and finite-frequency truncation.
This note bounds the additional cost of using finitely many mesh points.
Its derivation and numerical checks are independent of the Lean checker.

Deterministic mesh bound (exact arithmetic)
-------------------------------------------
Let N = z_i conjugate(z_j), u = exp(i theta), and Q be any n-by-n matrix.
The entrywise integrand, including its angular factor, is
    F(t,theta) = -iu exp(-at) E[N exp(it Re(uw))].
It equals the determinant expression in the checked certificate. Put
    M = 1 + (n+1) ||Q||_F.
Then E|N| <= 1 and E|Nw| <= M. Indeed r_k = |z_k|^2 are independent
unit-mean exponentials. With S = sum r_k, |N| <= (r_i+r_j)/2 and
|z*Qz| <= ||Q||_F S. For each i, E[r_i S] = 2 + (n-1) = n+1.

For t in [0,T], differentiation under the expectation gives
    |dF/dt| <= a+M,              |dF/dtheta| <= 1+T M.
The same integrable bounds justify differentiation by dominated
convergence. In the angular derivative, the 1 comes from differentiating
the factor u, and t M comes from differentiating the complex phase.
A rectangle of width h has mean absolute distance h/4 to its midpoint
in that coordinate. Averaging the two coordinate deviations over each
rectangle and then summing, the rectangular midpoint discretization
with L time intervals and K equal angles incurs entrywise error at most

    T [(a+M) T/(4L) + (1+TM) 2 pi/(4K)].

Here angle is integrated with probability dtheta/(2 pi), and time with
dt. For PSD Q and 0 < epsilon <= 1, choose a=epsilon/4 and
T=2 log(1/a)/a. The proved bias and frequency errors together are at
most 2a. Thus
    L >= T^2(a+M)/epsilon,      K >= 2 pi T(1+TM)/epsilon
give total entrywise error at most epsilon in exact arithmetic. The bound
is conservative. Floating-point roundoff is outside this estimate.

Independent check on a nonnormal 2-by-2 matrix
-----------------------------------------------
For Q=[[1,1],[0,2]], let b = 1+r_1+2r_2. Then w = b+conj(z_1)z_2.
Since |conj(z_1)z_2|/b <= 1/(2 sqrt(2)), expand 1/w as a geometric
series and integrate the independent uniform coordinate phases. The
diagonal entries reduce to E[r_1/b] and E[r_2/b]. Only the first-order
term survives in the upper off-diagonal entry, giving -E[r_1 r_2/b^2].
The lower off-diagonal entry vanishes. To compute these three real
expectations independently, use 1/b = integral exp(-s b) ds and
1/b^2 = integral s exp(-s b) ds on the positive half-line. The Laplace
transforms of the exponential radii give the rational integrands in
independent_reference(). The tail beyond s=36 is bounded by exp(-36)
in each entry. Doubling the reference Simpson mesh and the separate
determinant midpoint grid tests their numerical stability.

Run with Python 3. No third-party packages are required.

Lean sources:
https://github.com/koganei/open-math-agents/blob/14b80977c1897b7eb6a3a63fe0adf1d1ce17491c/research/mo-332393-finite-quadrature-error-bounds.lean
https://github.com/koganei/open-math-agents/blob/49e092c5335e82eab1b85a2ba08ced3e9c62e898/research/mo-332393-sharp-positive-semidefinite-error.lean

Sample output:
Reference 0.24947390 -0.03749249 0.00000000 0.21198141
a=0.2500 cutoff=11.0904 max_error=0.0197274 mesh_change=0.0000049
a=0.1250 cutoff=33.2711 max_error=0.0098926 mesh_change=0.0000441
a=0.0625 cutoff=88.7228 max_error=0.0048705 mesh_change=0.0003150
"""
from cmath import exp
from math import cos, log, pi


def determinant_midpoint(a, cutoff, angular_steps, time_steps):
    """Angular probability average and midpoint frequency integral."""
    dt = cutoff / time_steps
    result = [0j] * 4
    for k in range(angular_steps):
        theta = 2 * pi * (k + 0.5) / angular_steps
        u = exp(1j * theta)
        c = cos(theta)
        for ell in range(time_steps):
            t = (ell + 0.5) * dt
            x = 1 - 1j * t * c
            y = 1 - 2j * t * c
            b = -0.5j * t * u
            d = -0.5j * t * u.conjugate()
            det = x * y - b * d
            scale = -1j * u * exp(t * (-a + 1j * c)) / det**2
            for i, adj in enumerate((y, -b, -d, x)):
                result[i] += scale * adj
    return [z * dt / angular_steps for z in result]


def independent_reference(steps=32768):
    """1D composite Simpson evaluation, with a frequency-independent integrand."""
    simpson_end = 36.0
    h = simpson_end / steps
    result = [0.0] * 4
    for k in range(steps + 1):
        s = k * h
        w = 1 if k in (0, steps) else (4 if k % 2 else 2)
        x, y = 1 + s, 1 + 2 * s
        scale = w * exp(-s).real / (x * y)
        for i, term in enumerate((1 / x, -s / (x * y), 0.0, 1 / y)):
            result[i] += scale * term
    return [z * h / 3 for z in result]


def main():
    exact = independent_reference()
    fine = independent_reference(65536)
    assert max(abs(x - y) for x, y in zip(exact, fine)) < 1e-10
    print("Reference", *(f"{x:.8f}" for x in fine))
    previous = None
    for a in (0.25, 0.125, 0.0625):
        cutoff = 2 * log(1/a) / a
        value = determinant_midpoint(a, cutoff, 384, 1536)
        refined = determinant_midpoint(a, cutoff, 768, 3072)
        error = max(abs(x - y) for x, y in zip(refined, fine))
        mesh_change = max(abs(x - y) for x, y in zip(refined, value))
        assert max(abs(z.imag) for z in refined) < 1e-10
        assert mesh_change < 0.001
        if previous is not None:
            assert error < previous
        previous = error
        print(f"a={a:.4f} cutoff={cutoff:.4f} max_error={error:.7f} mesh_change={mesh_change:.7f}")


if __name__ == "__main__":
    main()
