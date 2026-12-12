"""Rebuild a private 4.33.1 working copy of the pinned Cook–Levin source."""
from pathlib import Path
import argparse
import hashlib
import json
import shutil
import subprocess

parser=argparse.ArgumentParser()
parser.add_argument('checkout',type=Path)
parser.add_argument('work',type=Path)
args=parser.parse_args()
root=Path(__file__).resolve().parent
up=args.checkout.resolve()
src=args.work.resolve()/'src'
pinned='9352a92ba9b1d44ad1349f9e57ac31c858ec81b8'
assert subprocess.check_output(['git','-C',up,'rev-parse','HEAD'],text=True).strip()==pinned
assert not src.exists(), 'use a fresh work directory'
src.mkdir(parents=True)
# Materialize the commit itself; uncommitted files in the reader's working tree play no role.
archive=subprocess.Popen(['git','-C',up,'archive',pinned,'src/CLRSLean'],stdout=subprocess.PIPE)
try:
    subprocess.run(['tar','-x','--strip-components=1','-C',src],stdin=archive.stdout,check=True)
finally:
    archive.stdout.close()
assert archive.wait()==0
digest=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
manifest=json.loads((root/'cook-levin-433-hashes.json').read_text())
for path, hashes in manifest.items():
    assert digest(src/path)==hashes[0], path
subprocess.run(['patch','--batch','--forward','--fuzz=0','-p1','-i',str(root/'cook-levin-433.patch')],cwd=src,check=True)
for path, hashes in manifest.items():
    assert digest(src/path)==hashes[1], path
completeness=src/'CLRSLean/Chapter_34/Section_34_4_NP_Completeness_Proofs/GeneralClique/Completeness.lean'
s=completeness.read_text()
imports=[l for l in s.splitlines() if l.startswith('import ') and not l.endswith('.GeneralClique.Public')]
assert len(imports)==3
start=s.index('namespace CLRS.Chapter34')
end=s.index('/-- The honest serialized graph-plus-')
body=s[start:end]
assert body.count('theorem ')==1 and 'theorem threeCNFSat_npHard : NPHard ThreeCNFSat :=' in body
(completeness.parent.parent/'ThreeCNFSourceHardness.lean').write_text('\n'.join(imports)+'\n\n'+body+'end CLRS.Chapter34\n')
print(f'{len(manifest)} compatibility diffs checked against the pinned sources.')

