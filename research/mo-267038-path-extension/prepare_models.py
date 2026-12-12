"""Stage the same proof sources for project Lean and the upstream CLRS-Lean release."""
from pathlib import Path
import sys

def stage(src, dest, native):
    proof=(src/'proofs/mo-267038.R2.H4.lean').read_text()
    a=proof.index('def oneStep {')
    b=proof.index('def readCount ',a)
    helpers='namespace PathExtension.PairMachine\nopen StateTransition\n'+proof[a:b]+'end PathExtension.PairMachine\n'
    (dest/'Machine.lean').write_text('import OMAStatements.S_mo_267038\n'+helpers)
    modules=['Alphabet','Frame','Unframe','Blocks','Interoperability','BinarySource']
    for name in modules:
        (dest/(name+'.lean')).write_bytes((src/(name+'.lean')).read_bytes())
    (dest/'FrameDriver.lean').write_bytes((src/'frame_driver.lean.txt').read_bytes())
    (dest/'MachineAudit.lean').write_bytes((src/'model_audit.lean.txt').read_bytes())
    if native:
        path=dest/'OMAStatements'
        path.mkdir(exist_ok=True)
        st=(src/'statements/mo-267038.lean').read_text().split('/-- The affirmative answer')[0]
        (path/'S_mo_267038.lean').write_text(st+'end OMA.S_mo_267038\n')
        (dest/'CLRSDefs.lean').write_text('import CLRSLean.Chapter_34.Section_34_3_NP_Completeness_And_Reducibility.Core\n')
        return
    merged=[proof,helpers]
    for name in ['Alphabet','Frame','Unframe','Blocks']:
        body=(src/(name+'.lean')).read_text()
        merged.append('\n'.join(line for line in body.splitlines() if not line.startswith('import ')))
    (dest/'proofs').mkdir(exist_ok=True)
    (dest/'proofs/mo-267038.R2.H4.lean').write_text('\n\n'.join(merged)+'\n')

if __name__=='__main__':
    stage(Path(sys.argv[1]),Path(sys.argv[2]),len(sys.argv)>3 and sys.argv[3]=='native')
