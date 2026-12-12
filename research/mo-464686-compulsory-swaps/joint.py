"""Assemble all obligations in one kernel environment without assuming the conclusion."""
from pathlib import Path
import sys

src = Path(__file__).resolve().parent
stage = Path(sys.argv[1]).resolve()
stage.mkdir(parents=True,exist_ok=True)
modules=[]
def put(name,source):
    output=stage/(name+'.lean')
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(source)
    modules.append(name)

def read(path):
    return (src/path).read_text()
def proof(suffix):
    return read('proofs/mo-464686.R1.'+suffix+'.lean')
def block(name):
    return '\n'.join(line for line in read(name+'.lean').splitlines() if not line.startswith('import ')).strip()
def rename(s,name):
    assert s.count('theorem OMA.solution :')==1
    return s.replace('theorem OMA.solution :','theorem SwapsCheck.'+name+' :')
def remove(s,name):
    b=block(name)
    assert s.count(b)==1,name
    return s.replace(b,'')

put('OMAStatements/S_mo_464686',read('statement.lean'))
put('OMAReductions/R_mo_464686_R1',read('reductions/mo-464686.R1.lean'))
put('OMAReductions/R_mo_464686_R1_H2_R1',read('reductions/mo-464686.R1.H2.R1.lean'))
source=proof('H2.R1.H1')
# Both source proofs define the NAE parser. Qualify one copy so they coexist.
put('CookSource',rename(source.replace('PathExtension','CookSourceNAE'),'formula'))
put('ColorTable',rename(proof('H2.R1.H2'),'table'))
put('SwapCorrect',rename(proof('H4'),'correct'))
# These generic machine sections are also contained verbatim in the Cook source.
machine=block('MachineBase')
for start,stop in [('section PLM32','end PLM56'),('namespace TM2Fin','end TM2Fin'),('namespace P156','end P156')]:
    shared=machine[machine.index(start):machine.index(stop)+len(stop)]
    assert shared in source
common=['MachineBase','BinaryCost','FrameMath','FrameCost']
def sharedLeaf(tag,name,extra):
    s=proof(tag)
    for module in common+extra:
        s=remove(s,module)
    return rename(s,name)

put('Verifier','import CookSource\n'+rename(remove(proof('H1'),'MachineBase'),'member'))
put('Clock','import Verifier\n'+sharedLeaf('H3','clock',['BoundDecode','SwapData']))
put('Routing','import Verifier\n'+sharedLeaf('H2.R1.H3','routing',[]))
put('Conclusion','''import Routing
import Clock
import ColorTable
import SwapCorrect

namespace SwapsCheck

theorem sourceHard : OMA.R_mo_464686_R1.H2 :=
  OMA.R_mo_464686_R1_H2_R1.main formula table routing

theorem npComplete : type_of% @OMA.S_mo_464686.main :=
  OMA.R_mo_464686_R1.main member sourceHard clock correct

#print axioms formula
#print axioms table
#print axioms routing
#print axioms sourceHard
#print axioms member
#print axioms clock
#print axioms correct
#print axioms npComplete
#check npComplete

end SwapsCheck
''')
put('Efficient',read('Efficient.lean'))
(stage/'modules').write_text('\n'.join(modules)+'\n')
