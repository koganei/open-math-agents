"""Adapt the pinned upstream CLRS-Lean proof to the project's Lean 4.33.1."""
import hashlib
import sys
from pathlib import Path

p=Path(sys.argv[1])
data=p.read_bytes()
assert hashlib.sha256(data).hexdigest()=='36252866e79e14ea4b23799afa86b66a03ad8136e964ac94b840b4e02830cbb2'
lines=data.decode().splitlines()
for i in (414,420,428,430,437,450):
    lines[i-1]=lines[i-1].replace('simp [','simp [Turing.TM2.stepAux, ')
for i in (498,514):
    lines[i-1]='    · simp [Turing.TM2.step] <;> exact Option.some_ne_none _'
lines[822]+=' <;> rfl'
for i,m in [(905,1),(927,2)]:
    lines[i-1]='\n'.join([
        f'            have transport : CompΓ h1 h2 (compk₁ h1 h2) = (h{m}.tm).Γ (h{m}.tm).k₁ := by simp [compk₁,h]',
        '            change _ = cast (congrArg List transport) (List.map (compOutputAlphabet h1 h2).invFun (eγ (g (f a))))',
        '            rw [cast_congrArg_List_map,List.map_map]',
        '            apply List.map_congr_left',
        '            intro a₁ _'])
lines[905]="""            change convOut h1 h2 (cast (congrArg (h2.tm).Γ h.symm) (h2.outputAlphabet.invFun a₁)) = cast transport ((compOutputAlphabet h1 h2).invFun a₁)
            rw [cast_congrArg_eq_ndrec]
            exact (compOutputAlphabet_invFun_reuse h1 h2 h a₁).symm"""
p.write_text('\n'.join(lines)+'\n')
