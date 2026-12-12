"""Assemble the finite-alphabet precoloring to optional-transpositions proof."""
from pathlib import Path
import sys
src=Path(__file__).resolve().parent
out=Path(sys.argv[1]) if len(sys.argv)>1 else src/'official'
(out/'proofs').mkdir(exist_ok=True,parents=True)
names='MachineBase BinaryCost FrameMath FrameCost BlockSwitches ThreeBlocks Ports ColorRoutes FirstChoice TableBits Triples ChoosePorts GridPorts RawSwitches Numbered NumberNetworks GridCorrect PortCost SwitchCost RegisteredSwitches'.split()
parts=['''import OMAReductions.R_mo_464686_R1_H2_R1
import Mathlib

/-! Route a cubic bipartite precoloring through three fixed lists of optional
transpositions. Each wire corresponds to a cell, including unused cells.
The three lists permute free cells inside left vertices, occupied cells inside
right vertices, and finally all slots of each destination color. The last list
removes token identities within colors, leaving a single full target.
Credit: @koganei for the routing construction and correctness proofs. Finite
machine combinators are adapted from @jonradoff and Google DeepMind PaperLib.
-/''']
for name in names:
    body=(src/(name+'.lean')).read_text()
    body='\n'.join(line for line in body.splitlines() if not line.startswith('import ')).strip()
    parts.append('section\n'+body+'\nend')
parts.append('theorem OMA.solution : OMA.R_mo_464686_R1_H2_R1.H3 := OrderedSwaps.Table.switches_obligation\n')
result='\n\n'.join(parts)
assert len(result.encode())<512*1024
(out/'proofs/mo-464686.R1.H2.R1.H3.lean').write_text(result)
