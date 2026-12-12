"""Encode factor hints and interval boundaries. Lean checks all of them."""
from math import prod
from pathlib import Path
import sys


def factor(n):
    d = 2
    result = []
    while d*d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            result.append((d, e))
        d += 1
    if n > 1:
        result.append((n, 1))
    return result


def join(pieces):
    if len(pieces) == 1:
        return pieces[0]
    m = len(pieces) // 2
    return '(Jump.trans ' + join(pieces[:m]) + ' ' + join(pieces[m:]) + ')'


def generate(path, group, first, end):
    lines = Path("literal.txt").read_text().splitlines()
    assert 0 <= first < end <= 13424
    source = ['''import Chunks
namespace ExactWalk
open OMA.S_oeis_a358175
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
''']
    links = []
    u = 15
    for i in range(end):
        n, x, s = map(int, lines[i+3].split())
        assert n == i+4
        if i >= first:
            if (i-first) % group == 0:
                a, b, c = i, s, u
                cells = []
            ps = [p for p, e in factor(s) for _ in range(e)]
            fs = factor(x)
            cells.append(f'({ps},{fs})'.replace(' ', ''))
        if x <= 20000:
            u |= 1 << x
        if i >= first and (i+1 == end or (i+1-first) % group == 0):
            v = s + prod((p**(e+1)-1)//(p-1) for p, e in fs) - x
            key = str(a)
            data = ',\n   '.join(cells)
            source.append(f"""private def rows{key} : List Row :=
  [{data}]

theorem step{key} : Jump {a} {b} {hex(c)} {i+1} {v} {hex(u)} :=
  verify_sound rows{key} (by decide +kernel)
""")
            links.append("step"+key)
    if (first, end) == (0, 13424):
        source.append("""/-- The next fixed point after 2051 is 13427. -/
theorem next_fixed :
    a 2051 = 2051 ∧ a 13427 = 13427 ∧ ∀ n, 2051 < n → n < 13427 → a n ≠ n :=
  result """ + join(links) + """
#print axioms ExactWalk.next_fixed
""")
    source.append('end ExactWalk\n')
    Path(path).write_text('\n'.join(source))


if __name__ == '__main__':
    generate('lean/WalkCert.lean', *(map(int, sys.argv[1:]) if len(sys.argv)>1 else [256, 0, 13424]))

