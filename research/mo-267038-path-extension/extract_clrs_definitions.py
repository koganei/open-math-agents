"""Copy public CLRS-Lean definitions, byte for byte, from a single pinned commit."""
from pathlib import Path
import hashlib
import re
import sys
import urllib.request

BASE = 'https://raw.githubusercontent.com/TankTechnology/CLRS-Lean/9352a92ba9b1d44ad1349f9e57ac31c858ec81b8/src/CLRSLean/Chapter_34/'
MODULES = [
    ('Section_34_1_Polynomial_Time.lean', 'clrs-time-dec12.lean.txt', ['Language','PolyTimeComputable','boolEncoding','pairEncoding']),
    ('Section_34_2_Polynomial_Time_Verification.lean', 'clrs-verification.txt', ['PolyTimeVerifiable']),
    ('Section_34_3_NP_Completeness_And_Reducibility/Core.lean', 'clrs-reducibility.txt', ['PolyTimeReducible','NPHard','NPComplete']),
]
DIGESTS = {
    'Section_34_1_Polynomial_Time.lean': '412af55a3c808afb5ca3f6b774f1cdd7c411615d7f52a51081561918cb16b187',
    'Section_34_2_Polynomial_Time_Verification.lean': 'd0b84b662c40f179f6a63f8a053f5afd134737fa1d5a3a1f9051940a2c314bbe',
    'Section_34_3_NP_Completeness_And_Reducibility/Core.lean': '13f012429dc30a17b198003a169e6ce4a490961d03b014ff37bc1dec3c84a1f5',
}

def extract(out, cache=None):
    chunks=['import PriorComposition', 'namespace CLRS.Chapter34']
    for module, local, names in MODULES:
        original=(cache/local).read_bytes() if cache else urllib.request.urlopen(BASE+module,timeout=30).read()
        assert hashlib.sha256(original).hexdigest()==DIGESTS[module], module
        source=original.decode()
        for name in names:
            start=re.search(r'^(?:def|abbrev) '+name+r'\b',source,re.M).start()
            end=source.index('\n\n',start)
            chunks.append(source[start:end])
    chunks.append('end CLRS.Chapter34')
    out.write_text('\n\n'.join(chunks)+'\n')

if __name__=='__main__':
    extract(Path(sys.argv[1]),Path(sys.argv[2]) if len(sys.argv)>2 else None)
