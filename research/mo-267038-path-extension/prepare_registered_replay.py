"""Stage a single Lean environment for the seven official files and original conclusion."""
from pathlib import Path
import shutil
import subprocess
import sys

src = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=True)
def text(path):
    return (src/path).read_text()
def put(name, source):
    target = out/(name+'.lean')
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(source)
def strip(source):
    return '\n'.join(l for l in source.splitlines() if not l.startswith(('import ','#print axioms '))).strip()
def ending(source):
    return source[source.rindex('theorem OMA.solution :'):]
prefix = 'mo-267038.R2'
h1, h3, h4 = [text('proofs/'+prefix+f'.H{i}.lean') for i in (1,3,4)]
source, writer = [text('proofs/'+prefix+f'.H2.R1.H{i}.lean') for i in (1,2)]
put('OMAStatements/S_mo_267038',text('statements/mo-267038.lean'))
put('OMAReductions/R_mo_267038_R2',text('reductions/'+prefix+'.lean'))
put('OMAReductions/R_mo_267038_R2_H2_R1',text('reductions/'+prefix+'.H2.R1.lean'))
put('H1Candidate',h1)
put('OfficialGraphFacts',h3.replace('theorem OMA.solution :','theorem PathExtension.project_equivalence :'))
# Both official leaves contain the same parser and definition of the raw Boolean language.
for mod in ['CanonicalData','CanonicalParser','CanonicalLanguage']:
    block=strip(text(mod+'.lean'))
    assert source.count(block)==writer.count(block)==1,mod
for mod in ['CanonicalData','CanonicalParser','CanonicalLanguage','CanonicalBits','CanonicalAccess','CanonicalReduction','PaperBridge','PaperCases']:
    s=text(mod+'.lean')
    if mod not in ['PaperCases']:
        assert strip(s) in (source if mod=='PaperBridge' else writer),mod
    put(mod,s)
for prog,mod in [('prepare_board433.py','Board433'),('prepare_canonical_grid.py','CanonicalGrid')]:
    subprocess.run([sys.executable,src/prog,out/(mod+'.lean')],check=True)
    assert strip((out/(mod+'.lean')).read_text()) in writer,mod
# Use the proof of Cook–Levin actually shipped in the official source leaf.
a=source.index('/-!\nAdapted from @jonradoff')
b=source.index('\nend\n\nsection\nnamespace PathExtension.PaperBridge',a)
put('PaperSource','import OMAReductions.R_mo_267038_R2\n'+source[a:b]+'\n')
source_step=ending(source).replace('theorem OMA.solution :','theorem PathExtension.source_step :')
writer_step=ending(writer).replace('theorem OMA.solution :','theorem PathExtension.writer_step :')
assert 'PathTranscript.short_witness' in ending(h4)
put('RegisteredRoot','''import OMAReductions.R_mo_267038_R2_H2_R1
import PaperBridge
import CanonicalReduction

'''+source_step+'\nopen PathExtension PathExtension.CanonicalNAE OMA.S_mo_267038 in\n'+writer_step+'''
theorem PathExtension.registered_hardness : OMA.R_mo_267038_R2.H2 :=
  OMA.R_mo_267038_R2_H2_R1.main PathExtension.source_step PathExtension.writer_step

theorem PathExtension.registered_root : type_of% @OMA.S_mo_267038.main :=
  OMA.R_mo_267038_R2.main OMA.solution PathExtension.registered_hardness
    PathExtension.project_equivalence PathTranscript.short_witness

#print axioms PathExtension.source_step
#print axioms PathExtension.writer_step
#print axioms PathExtension.registered_hardness
#print axioms PathExtension.registered_root
''')

