"""Stage the registered graph proof and the binary hardness bridge together."""
from pathlib import Path
import sys
from prepare_models import stage


def graph_stage(src, out):
    stage(src, out, True)
    full = (src/'proofs/mo-267038.R2.H3.lean').read_text()
    before_wrap, separator, _ = full.partition('/-- Once machine hardness')
    assert separator and 'theorem cnf_length ' in before_wrap
    project_import = 'import OMAReductions.R_mo_267038_R2'
    assert before_wrap.startswith(project_import+'\n')
    (out/'GraphFacts.lean').write_text(before_wrap.replace(project_import,'import OMAStatements.S_mo_267038',1))
    for module in ['ListCNF','CNFSize']:
        (out/(module+'.lean')).write_text('import GraphFacts\n')
    for module in ['NativeAnchor','NativeDecode','DecodeMachine','NativeGraph','NativeBounds','NormalizeCNF','NativeGraphAudit','NativeCases']:
        (out/(module+'.lean')).write_bytes((src/(module+'.lean')).read_bytes())


if __name__ == '__main__':
    graph_stage(Path(sys.argv[1]),Path(sys.argv[2]))
