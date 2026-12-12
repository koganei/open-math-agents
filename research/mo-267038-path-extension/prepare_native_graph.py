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
    for module in ['ListCNF','CNFSize','NamedTriples','GridModel']:
        (out/(module+'.lean')).write_text('import GraphFacts\n')
    for module in ['NativeAnchor','NativeDecode','DecodeMachine','NativeGraph','NativeBounds','NormalizeCNF','RecordNative','ClauseRecords','ClauseWidth','ClauseSelect','StrictCNF','SharedNAE','TagMachine','SplitMachine','NamedGraph','NamedCases','WordOps','WordChoice','PointQuery','BoundedRows','BoundedLoop','UnaryOps','UnaryLogic','UnaryArithmetic','WordLookup','ArrayLookup','RankSelect','GraphLayout','LayoutWriter','BoardAccess','BoardIndex','BoardAdj','BoardBits','BoardRequests','BoardWriter','BoardCases','RectGrid','RectWriter','RecordSelect','LiteralAccess','FormulaSize','FialaRing','FialaCoordinates','FialaPlacement','FiniteChoice','FialaClause','FialaGrid','RegisteredHardness','RectCases','FialaCases','CardOne','WordArrays','ArrayProofs','GraphView','FiniteTests','PathTests','IndexedTranscript','PathQueries','Coverage','GraphLayer','DepthSearch','BridgeSearch','Membership','VerifierExecution','MembershipCases','NativeGraphAudit','NativeCases']:
        (out/(module+'.lean')).write_bytes((src/(module+'.lean')).read_bytes())

    reduction = (src/'reductions/mo-267038.R2.lean').read_text()
    goals, marker, _ = reduction.partition('\ntheorem main : H1')
    assert marker and 'def H2 : Prop' in goals
    (out/'RegisteredGoals.lean').write_text(goals+'\nend OMA.R_mo_267038_R2\n')

    h4 = (src/'proofs/mo-267038.R2.H4.lean').read_text()
    proof_end = h4.index('namespace PathTranscript.PairMachine')
    verifier = h4.rindex('namespace PathTranscript',0,h4.index('def cubicTest'))
    (out/'VerifierFacts.lean').write_text(h4[:verifier].replace(project_import,'import RegisteredGoals',1))
    (out/'ExecutableVerifier.lean').write_text('import VerifierFacts\nimport CardOne\n'+h4[verifier:proof_end])
    statement = (src/'statements/mo-267038.lean').read_text()
    original = statement[statement.index('theorem main :'):].split(' := by',1)[0]
    assert original == 'theorem main : InNP Recognition ∧ NPHard Recognition'
    (out/'CheckedOriginal.lean').write_text('import Membership\nnamespace OMA.S_mo_267038\n'+
        original+' := PathExtension.PathMembership.recognition_np_complete\nend OMA.S_mo_267038\n')
    stages = [
        ('Records','Machine',['RecordMachine','RecordCall','RecordPhases','RecordRuns','RecordPoly']),
        ('Focus','RecordPoly',['FocusMachine','FocusPhases','FocusRows','FocusPoly','FocusIndex']),
        ('IterMachine','RecordPoly',['IterMachine','IterPhases','IterRuns','IterPoly'])
    ]
    for namespace,previous,modules in stages:
        name = 'PathTranscript.'+namespace
        chunks = h4.split('\nnamespace '+name+'\n')[1:]
        assert len(chunks) >= len(modules)
        for module,chunk in zip(modules,chunks):
            body, end, _ = chunk.partition('\nend '+name)
            assert end
            (out/(module+'.lean')).write_text('import '+previous+'\nnamespace PathExtension.'+namespace+'\n'+
                body.replace('PathTranscript.', 'PathExtension.')+'\nend PathExtension.'+namespace+'\n')
            previous = module


if __name__ == '__main__':
    graph_stage(Path(sys.argv[1]),Path(sys.argv[2]))
