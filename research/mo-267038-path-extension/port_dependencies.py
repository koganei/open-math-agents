"""Build the pinned Cook–Levin dependency graph in an initialized project-toolchain environment."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument('root', type=Path)
parser.add_argument('targets', nargs='+')
parser.add_argument('--workers', type=int, default=2)
args = parser.parse_args()
root = args.root.resolve()
src, out, logs = (root / name for name in ('src', 'lib', 'logs'))
out.mkdir(exist_ok=True)
logs.mkdir(exist_ok=True)
env = os.environ | {'LEAN_PATH': str(out) + ':' + os.environ['LEAN_PATH'], 'LEAN_NUM_THREADS': '2'}
imports = re.compile(r'^\s*(?:(?:public|private|meta|all)\s+)*import\s+([\w.]+)', re.M)
graph = {}

def file(base, module, suffix):
    return base.joinpath(*module.split('.')).with_suffix(suffix)

def visit(name):
    if name not in graph:
        source = file(src, name, '.lean').read_text()
        graph[name] = {n for n in imports.findall(source) if n.startswith('CLRSLean.')}
        for dep in graph[name]:
            visit(dep)

for name in args.targets:
    visit(name)
sorter = TopologicalSorter(graph)
sorter.prepare()
print(f'{len(graph)} required modules', flush=True)

def build(name):
    source, binary = file(src, name, '.lean'), file(out, name, '.olean')
    newest = max([source.stat().st_mtime_ns] + [file(out, n, '.olean').stat().st_mtime_ns for n in graph[name]])
    if binary.exists() and binary.stat().st_mtime_ns >= newest:
        return True
    binary.parent.mkdir(parents=True, exist_ok=True)
    stage = binary.with_suffix('.stage.olean')
    opts=[] if name.endswith('.Section_34_1_Polynomial_Time.Composition') else ['-Dbackward.isDefEq.respectTransparency=false']
    with (logs / (name + '.log')).open('w') as log:
        run = subprocess.run(['lean', *opts, '-Ddoc.verso=true', '-Dpp.unicode.fun=true', '-R', str(src),
                              '-o', str(stage), str(source)], cwd=src, env=env, stdout=log, stderr=subprocess.STDOUT)
    if run.returncode:
        message=(logs/(name+'.log')).read_text()
        lines=message.splitlines()
        for index,line in enumerate(lines):
            if ': error' in line:
                print('\n'.join(lines[index:index+9]),flush=True)
                break
        print(f'{name}: Lean exit {run.returncode}',flush=True)
        return False
    stage.replace(binary)
    return True

failed = set()
blocked = set()
done = 0
with ThreadPoolExecutor(max_workers=args.workers) as pool:
    futures = {}
    ready = []
    while sorter.is_active():
        for n in sorted(sorter.get_ready()):
            if graph[n] & (failed | blocked):
                blocked.add(n)
                sorter.done(n)
            else:
                ready.append(n)
        while ready and len(futures) < args.workers:
            n = ready.pop(0)
            futures[pool.submit(build, n)] = n
        if futures:
            finished, _ = wait(futures, return_when=FIRST_COMPLETED)
            for f in finished:
                n = futures.pop(f)
                if f.result():
                    done += 1
                else:
                    failed.add(n)
                    print('FAILED', n, flush=True)
                sorter.done(n)
print(f'{done} compiled, {len(failed)} failed, {len(blocked)} downstream', flush=True)
raise SystemExit(bool(failed))

