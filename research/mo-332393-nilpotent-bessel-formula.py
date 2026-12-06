"""The Gaussian matrix expectation can fail to commute with Q (MO 332393).

Let z be a standard complex Gaussian vector and Q have just one nonzero
entry, Q[1,2]=c, using one-based indices. Assume c is nonzero. Write
h=1/|c|^2 and define
    p = 2 sqrt(h) K_1(2 sqrt(h)),   d = 2 h K_2(2 sqrt(h)).
The leading 2-by-2 block of E[zz*/(1+z*Qz)] is

    [ 1-d              -c(1-d-hp) ]
    [ p/c                    1-d   ].

The remaining diagonal entries equal 1-p and all other entries vanish.
In particular its commutator with Q has nonzero diagonal entries of
opposite signs, of absolute value p. No scalar analytic matrix function
of Q alone can represent the expectation on all nonnormal matrices.

Derivation
----------
Put X=|z_1|^2, Y=|z_2|^2, and s=conj(z_1)z_2. Then X,Y are independent
unit-mean exponentials and the angle of s is independent and uniform.
All entries are absolutely integrable by the general existence result
for non-Hermitian Q. Condition on X,Y. For |cs|<1 the angular means of
(1,conj(s),s)/(1+cs) are (1,-cXY,0), by the geometric series. For
|cs|>1 expand instead in powers of (cs)^(-1); the same means are
(0,0,1/c). The boundary XY=h has probability zero. Independent centered
Gaussian coordinates give the entries outside the leading block.

Direct integration over Y now gives
    P(XY>h)           = integral exp(-x-h/x) dx = p,
    E[X; XY>h]        = integral x exp(-x-h/x) dx = d,
    E[XY; XY>h]       = integral (x+h) exp(-x-h/x) dx = d+h p.
All integrals are over the positive real axis. By symmetry the same
first-moment formula holds for Y. Substituting x=h/t in NIST DLMF
10.32.10 identifies the integrals with K_1 and K_2.
Reference: https://dlmf.nist.gov/10.32.E10
Integrability: https://github.com/lefttosolve2/open-math-agents/pull/161598#issuecomment-7451633839

The independent check below computes each integral twice, first using
the exponential-radius formulas above and then using the angular and
frequency determinant formula. No special-function package is needed.
The analytic derivation is separate from the numerical check.
"""
from cmath import exp
from math import cos, pi


def conditional_answer(c, intervals=65536):
    h = 1 / abs(c)**2
    width = 44 / intervals
    p = d = 0.0
    for k in range(intervals):
        x = (k + 0.5) * width
        y = exp(-x - h/x).real * width
        p += y
        d += x * y
    return (1-d, -c*(1-d-h*p), p/c, 1-d)


def determinant_answer(c, a, cutoff, angles, times):
    # For this Q the Hermitian pencil has the two eigenvalues +/-|c|/2.
    result = [0j] * 4
    width = cutoff / times
    for k in range(angles):
        theta = 2 * pi * (k + 0.5) / angles
        u = exp(1j * theta)
        phase_rate = -a + 1j*cos(theta)
        for ell in range(times):
            t = (ell + 0.5) * width
            scale = -1j*u*exp(t*phase_rate)/(1+(t*abs(c)/2)**2)**2
            upper = 0.5j*t*u*c
            lower = 0.5j*t*(u*c).conjugate()
            for j, entry in enumerate((1, upper, lower, 1)):
                result[j] += scale * entry
    return [v * width / angles for v in result]


if __name__ == "__main__":
    # A genuinely complex c also checks conjugation and phase orientation.
    c = (3+4j)/5
    ref = conditional_answer(c)
    assert max(abs(x-y) for x,y in zip(ref,conditional_answer(c,32768))) < 1e-10
    print("Conditional result:", *(f"{z:.7f}" for z in ref))
    previous = 1.0
    for a in (0.1, 0.05, 0.025):
        est = determinant_answer(c, a, 100, 384, 6144)
        err = max(abs(x-y) for x,y in zip(ref,est))
        print(f"a={a:.3f} maximum absolute discrepancy={err:.7f}")
        assert err < previous
        previous = err
    assert previous < 0.02
