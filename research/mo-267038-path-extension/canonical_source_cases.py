"""Independent grammar and truth-table vectors for the raw binary NAE language."""
from itertools import product
from random import Random
import re

literal = re.compile(r"([01])(1*)0")
formula = re.compile(r"(?:(?:[01]1*0){3})*")


def codes(word):
    if not formula.fullmatch(word):
        return None
    return tuple(2 * len(match[2]) + int(match[1]) for match in literal.finditer(word))


def satisfiable(tags):
    if tags is None:
        return False
    indices = sorted({x // 2 for x in tags})
    for values in product((False, True), repeat=len(indices)):
        assignment = dict(zip(indices, values, strict=True))
        truth = [assignment[x // 2] == bool(x % 2) for x in tags]
        if all(len(set(truth[i:i + 3])) > 1 for i in range(0, len(truth), 3)):
            return True
    return False


def corpus():
    for length in range(16):
        yield from map(''.join, product('01', repeat=length))
    rng = Random(267038)
    for _ in range(100):
        labels = rng.sample(range(65), rng.randrange(1, 6))
        tags = [2 * rng.choice(labels) + rng.randrange(2) for _ in range(3 * rng.randrange(1, 9))]
        word = ''.join(str(n % 2) + '1' * (n // 2) + '0' for n in tags)
        yield word
        yield word[:-1]
        yield word + '1'


if __name__ == '__main__':
    for word in dict.fromkeys(corpus()):
        tags = codes(word)
        print(word, '-' if tags is None else ' '.join(map(str, tags)), int(satisfiable(tags)), sep=',')

