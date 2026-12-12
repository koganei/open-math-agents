"""Reuse the two independently verified native libraries from the cubic-path companion."""
from pathlib import Path
import hashlib,sys
src=Path(__file__).resolve().parent
old=Path(sys.argv[1])
out=Path(sys.argv[2]) if len(sys.argv)>2 else src/'official'
(out/'proofs').mkdir(parents=True,exist_ok=True)
def load(i,sha):
    p=old/'proofs'/f'mo-267038.R2.H2.R1.H{i}.lean'
    data=p.read_bytes()
    assert hashlib.sha256(data).hexdigest()==sha
    return data.decode()
header='import OMAReductions.R_mo_464686_R1_H2_R1\nimport Mathlib\n\n'
one=load(1,'b1f3ef3edefe4c5aa6d415b2c0b449df79120acf1542211f92743902a5e48fd9')
one=one[one.index('/-!'):]
start=one.index('theorem cpt_encodePair :')
end=one.index('theorem inNP_paper_of_stmt',start)
one=one[:start]+(src/'SourcePair.lean.txt').read_text()+'\n'+one[end:]
one=one.replace('OMA.S_mo_267038.NPHard','OrderedSwaps.SourceHard')
one=one.replace('OMA.S_mo_267038.encodePair','OMA.S_mo_464686.encodeWords').replace('OMA.S_mo_267038.','OMA.S_mo_464686.')
one=one.replace('OMA.R_mo_267038_R2_H2_R1.H1','OMA.R_mo_464686_R1_H2_R1.H1')
sourceHard='''open OMA.S_mo_464686 in
def OrderedSwaps.SourceHard (L : Language) :=
  ∀ A : Language, InNP A → ∃ f : Word → Word, PolyTime id id f ∧ ∀ w,A w ↔ L (f w)
'''
two=load(2,'918461a391a16d1236d0becb0d5ffc9e2953adfc53988c1b9fd823516b549f68')
two=two[two.index('/-!'):two.index('def toGraph (w : List Bool)')]
two+='end PathExtension.CanonicalNAE\nend\n'
model=(old/'statements/mo-267038.lean').read_text().split('namespace OMA.S_mo_267038',1)[1].split('/-- The affirmative answer',1)[0]
two=('namespace SwapsPrecolor.Model\n'+model+'end SwapsPrecolor.Model\n\n'+two.replace('OMA.S_mo_267038','SwapsPrecolor.Model')+'\n'+(src/'TableSource.lean.txt').read_text())
for i,body in enumerate([sourceHard+'\n'+one,two],1):
    result=header+body
    assert 'sorry' not in result and len(result.encode())<=512*1024
    (out/'proofs'/f'mo-464686.R1.H2.R1.H{i}.lean').write_text(result)

