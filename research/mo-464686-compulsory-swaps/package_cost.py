"""Build the polynomial-time bit writer against the registered finite-stack model."""
from pathlib import Path
import sys

src=Path(__file__).resolve().parent
out=Path(sys.argv[1]) if len(sys.argv)>1 else src/'official'
(out/'proofs').mkdir(exist_ok=True,parents=True)
common='MachineBase BinaryCost FrameMath FrameCost BoundDecode SwapData'.split()
writer='WriterSpec Layout AddressCost EmitCost RegisteredCost'.split()
def assemble(names,obligation,proof):
    parts=['import OMAReductions.R_mo_464686_R1\nimport Mathlib\n']
    for name in names:
        body=(src/(name+'.lean')).read_text()
        body='\n'.join(line for line in body.splitlines() if not line.startswith('import ')).strip()
        parts.append('section\n'+body+'\nend\n')
    parts.append('theorem OMA.solution : OMA.R_mo_464686_R1.'+obligation+' := '+proof+'\n')
    leaf='\n'.join(parts)
    assert len(leaf.encode())<512*1024
    (out/'proofs'/('mo-464686.R1.'+obligation+'.lean')).write_text(leaf)
assemble(common+writer,'H3','OrderedSwaps.Cost.writer_obligation')

if '--member' in sys.argv[2:]:
    membership='TraceMath Certificate Acceptance VerifierCost RegisteredMember'.split()
    assemble(common+membership,'H1','OrderedSwaps.Verify.member_obligation')
