"""Integer-only tests of the three transforms. No asymptotic assumption."""
from hashlib import sha256
from math import comb, lcm


def exact(limit, maxk):
    # Rows of p(n,k), using the recurrence on the presence of a singleton.
    rows = [[1] + [0] * limit]
    for k in range(1, maxk + 1):
        r = [0] * (limit + 1)
        for n in range(k, limit + 1):
            r[n] = rows[k-1][n-1] + r[n-k]
        rows.append(r)
    return rows


def diff(rows, M, m):
    return sum(rows[k][M] * rows[m-k][M] - rows[k][M-1] * rows[m-k][M+1]
               for k in range(1, m))


def newton(vals):
    out = []
    while vals:
        out.append(vals[0])
        vals = [b-a for a, b in zip(vals, vals[1:])]
    return out


def progression_test(i):
    m = i + 2
    S = lcm(*range(1, m)) // 2
    B = 2**39 * m**12
    rows = exact(2*S*(i+3)+1, m-1)
    digest = sha256()
    for a in range(1, S+1):
        small = newton([diff(rows, 2*(a+S*t), m) for t in range(i+3)])
        assert small[i+1:] == [0, 0]
        # Shift the Newton expansion to the first n = a mod S at or above B.
        shift = (B-a+S-1)//S
        assert B <= a+S*shift < B+S
        b = [comb(shift, h) for h in range(i+1)]
        large = [sum(b[h-j]*small[h] for h in range(j, i+1)) for j in range(i+1)]
        assert min(large) >= 0 and large[0] > 0
        digest.update((str(large)+'\n').encode())
    print('degree', i, 'residues', S, 'sha256', digest.hexdigest())
    return S


def check_layers(N):
    # The second table uses the maximum allowed part, instead of the number of parts.
    rows = exact(2*N+1, 2*N)
    capped = [[1]+[0]*(2*N+1)]
    for k in range(1, 2*N+1):
        f = capped[-1].copy()
        for j in range(k, len(f)):
            f[j] += f[j-k]
        capped.append(f)
    nb = 0
    digest = sha256()
    for n in range(3, N+1):
        M = 2*n
        for m in range(3, M+1):
            value = 0
            for k in range(1, min(m-1, n)+1):
                u, v = M-2*k, M-m+k
                value += (capped[m-k][v] * capped[k][u] -
                          capped[m-k][v-1] * capped[k][u+1])
            assert value == diff(rows, M, m) and value > 0, (n, m, value)
            digest.update(f'{n} {m} {value}\n'.encode())
            nb += 1
    print('lower-range instances', nb, 'through n', N, 'sha256', digest.hexdigest())


def check_projection(N):
    # A separate construction, multiplying allowed-part geometric polynomials.
    limit = 4*N
    t = [[0]*(limit+1) for _ in range(limit+1)]
    t[0][0] = 1
    for j in range(1, limit+1):
        for a in range(j, limit+1):
            for b in range(1, a+1):
                t[a][b] += t[a-j][b-1]
    rows = exact(limit, limit)
    assert all(t[a][k] == rows[k][a] for a in range(limit+1) for k in range(limit+1))
    count = 0
    for M in range(2, 2*N+1):
        for m in range(2, 2*M+1):
            # Extract the zero frequency of (2-z-z^-1) times the pair polynomial
            # in z^(area_1-M), with a modulus larger than every relevant frequency.
            order = 2*M + 5
            cyclic = [0]*order
            for a in range(2*M+1):
                p = sum(t[a][b] * t[2*M-a][m-b] for b in range(m+1))
                for d, factor in ((0,2),(-1,-1),(1,-1)):
                    cyclic[(a-M+d)%order] += factor*p
            assert cyclic[0] == 2*diff(rows, M, m)
            count += 1
    print('Fourier projections, including odd middle indices', count)


if __name__ == '__main__':
    check_projection(14)
    check_layers(128)
    print('translated certificates', sum(progression_test(i) for i in range(1, 12)))

