"""Independent Fiala table instances with the canonical variable count."""
from pathlib import Path
import runpy
import sys

base = Path(__file__).resolve().parent
reference = runpy.run_path(str(base / 'formula_cases.py'))

def main():
    for _, triples in reference['formulas']():
        largest = max((i for clause in triples for i, _ in clause), default=0)
        height, width, edges = reference['graph'](largest + 1, triples)
        literals = ' '.join(str(2 * i + int(positive)) for clause in triples for i, positive in clause)
        print(largest + 1, len(triples), literals, reference['completion']['raw'](height, width, edges), sep=',')

if __name__ == '__main__':
    main()

