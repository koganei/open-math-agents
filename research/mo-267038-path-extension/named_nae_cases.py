"""Cross-check the raw decoder, padding, scoped variable names, and NAE truth values."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from binary_cnf_cases import canonical, cases, decode, evaluate

def padded(clause):
    if 1 <= len(clause) <= 3:
        return [tuple(clause + [clause[-1]] * (3-len(clause)))]
    return [((0, True),)*3, ((0, False),)*3]


def converted(triples):
    def name(literal):
        i, sign = literal
        return (i + 3) * 2 + int(not sign)
    def lift(literal):
        i, sign = literal
        return (2*i+1, sign)
    for a, b, c in triples:
        x, y = name(a), name(b)
        aux = 2*((x+y)**2 + x + 1)
        yield lift(a), lift(b), (aux, True)
        yield (aux, False), lift(c), (0, True)


def nae_sat(cs):
    # Branch on variables occurring in the formula. Auxiliary names are sparse.
    variables = sorted({i for c in cs for i, _ in c})
    for values in product((False, True), repeat=len(variables)):
        assignment = dict(zip(variables, values, strict=True))
        if all(len({assignment[i] == sign for i, sign in c}) == 2 for c in cs):
            return True
    return False


def render(triples):
    return ';'.join(','.join(('+' if sign else '-') + str(i) for i, sign in c) for c in triples)


def vectors():
    lits = list(product(range(2), (False, True)))
    words = dict.fromkeys(cases())
    for a, b, c, d in product(lits, repeat=4):
        words[canonical([[a,b,c],[a,b,d]])] = None
    for formula in [[[(17,False),(1,True),(13,False)]], [[(4, True)]*3, [(4,False)]*3],
                    [[(2, True),(3, False),(0, False)],[(2, True),(3, False),(0, True)],[(2,False)],[(3,True)]]]:
        words[canonical(formula)] = None
    for bits in words:
        source = decode(bits)
        if source is None:
            continue
        strict = [t for c in source for t in padded(c)]
        output = list(converted(strict))
        accept = evaluate(source)
        assert nae_sat(output) == accept, (bits, source, output)
        assert len(output) == 2 * len(strict)
        yield bits, str(int(accept)), render(strict), render(output)


if __name__ == '__main__':
    for row in vectors():
        print(*row, sep='|')

