"""Generate binary source test cases using an independent total CLRS decoder and SAT oracle."""
from itertools import product
from random import Random


def word(syms):
    return ''.join(format(x, '03b') for x in syms)


def decode(bits):
    codes = [bits[i:i+3] for i in range(0, len(bits), 3)]
    if any(len(s) != 3 or int(s, 2) >= 5 for s in codes):
        return None
    xs = [int(s, 2) for s in codes]
    f = []
    i = 0
    while i < len(xs):
        if xs[i] == 0:
            f.append([])
            i += 1
        elif not f:
            i += 1
        elif xs[i] in (1, 2) and xs[i+1:i+3] == [3, 4]:
            end = i+3
            while end < len(xs) and xs[end] == 4:
                end += 1
            f[-1].append((end-i-3, xs[i] == 1))
            i = end
        else:
            f[-1].append((0, True))
            i += 1
    return f


def evaluate(f):
    if f is None or any(not c or len(c) > 3 for c in f):
        return False
    variables = sorted({i for c in f for i,_ in c})
    for values in product((False, True), repeat=len(variables)):
        assign = dict(zip(variables, values, strict=True))
        if all(any(assign[i] == sign for i, sign in c) for c in f):
            return True
    return False


def canonical(f):
    return word([x for c in f for x in [0]+[s for i,b in c for s in [1 if b else 2, 3]+[4]*(i+1)]])


def cases():
    for n in range(12):
        for bits in product('01', repeat=n):
            yield ''.join(bits)
    for n in range(6):
        for syms in product(range(5), repeat=n):
            yield word(syms)
    for f in [[], [[]], [[(0,True)],[(0,False)]], [[(4,True)]], [[(3,False),(1,True)]],
              [[(0,True),(0,True),(0,False)]], [[(0,True)]*4], [[(2,True)],[],[(0,True)]]]:
        yield canonical(f)
    rng = Random(267038)
    for _ in range(350):
        f = [[(rng.randrange(4),bool(rng.randrange(2))) for _ in range(rng.randrange(1,5))]
             for _ in range(rng.randrange(1,5))]
        good = canonical(f)
        yield good
        at = rng.randrange(len(good)+1)
        yield good[:at]+word([rng.randrange(5)])+good[at:]
        yield good[:at]+good[at+1:]


if __name__ == '__main__':
    for bits in dict.fromkeys(cases()):
        f = decode(bits)
        value = evaluate(f)
        print(bits, 'x' if f is None else canonical(f), int(value), sep=',')
