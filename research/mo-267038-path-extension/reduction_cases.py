"""Emit raw source words and expected target bit strings for the Lean reduction."""
import importlib.util
from pathlib import Path
from itertools import product

here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("verify",here/"verify.py")
verify=importlib.util.module_from_spec(spec)
spec.loader.exec_module(verify)


def word(n,edges,marked):
    fields = []
    for e in product(range(n),repeat=2):
        fields.append('000' if e not in edges else '100' if e not in marked else ('101','110','111')[marked[e]])
    return '1'*n+'0'+''.join(fields)


def output(n,edges,marked):
    return ''.join(map(str,verify.graft.reduce_precoloring(n,edges,marked).bits()))


def main():
    for n,edges,marked in [(0,set(),{}),*verify.samples()]:
        print(f'1,{word(n,edges,marked)},{output(n,edges,marked)}')
    all3=set(product(range(3),repeat=2))
    reject=output(3,all3,{(0,0):0,(0,1):0})
    assert len(reject)==487
    canonical=word(3,all3,{})
    malformed={''.join(bits) for k in range(5) for bits in product('01',repeat=k)}-{'0'}
    malformed.update({canonical[:-1],canonical+'0',word(3,all3-{(0,0)},{}),word(4,set(),{}),
                      *(canonical[:4]+symbol+canonical[7:] for symbol in ('010','001','011'))})
    for x in sorted(malformed):
        print(f'0,{x},{reject}')


if __name__=='__main__':
    main()
