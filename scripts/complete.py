#!/usr/bin/env python3
"""Rebuild every literal proof in a clean directory, then combine in catalogue order."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import re
import signal
import subprocess

from audit import BAD
from witness import catalog, require

REPO = Path(__file__).resolve().parents[1]
HERE = REPO / "kernel"


def tree(nodes, op):
    while len(nodes) > 1:
        nodes = [f"({op} {a} {b})" for a, b in zip(nodes[::2], nodes[1::2])] + (
            nodes[-1:] if len(nodes) % 2 else [])
    return nodes[0]


BASE = ['KernelRead', 'RayPacked', 'PackedRead', 'RayGrid', 'GridRead',
        'RayShards', 'ShardRead', 'RayLocal', 'RayRapid', 'RapidRead', 'Geo']
AX = '[propext, Classical.choice, Quot.sound]'
PACKETS = '61f9fa2fc60115a5f599f1ab9d65413da8ad3bf680084d37efeb890d0da23b24'
FINAL = ['sevenList_done','eightList_done','routing_iff_positive','eight_sites_positive']
LIMITS = ['set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0']


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def label(n, i):
    return f'seven{i:02}' if n == 7 else f'ray{i:04}'


def metric(ds):
    """The kernel checks these hints against the distances, both support lists and all triangle inequalities."""
    sites = range(8)
    require(len(ds) == 28 and all(0 <= d < 256 for d in ds), 'invalid distance vector')
    mat = [[0]*8 for _ in sites]
    for (u, v), d in zip(combinations(sites, 2), ds):
        mat[u][v] = mat[v][u] = d
    grid = sum(mat[u][v] << (64*u+8*v) for u in sites for v in sites)
    edges, demands = [], []
    for u, v in combinations(sites, 2):
        d = mat[u][v]
        if all(d < mat[u][k] + mat[v][k] for k in sites if k not in (u, v)):
            edges.append((u, v))
        if d > 0 and all(abs(mat[u][k]-mat[v][k]) < d for k in sites if k not in (u, v)):
            demands.append((u, v))
    return f'{grid} {edges} {demands}'


def groups(data):
    yield 'Seven', 'KernelRead', 7, list(range(1, 47))
    geometric = [i for i, r in enumerate(data['8'], 1) if r['route'] != 'entropy']
    for j in range(0, len(geometric), 40):
        yield f'Geo{j:04}', 'Geo', 8, geometric[j:j+40]
    for name, kind, ids in json.loads((HERE/'plan.json').read_text()):
        require(re.fullmatch(r'(Block|E|S)[0-9]+', name) and kind in
                ('GridRead', 'RapidRead', 'ShardRead', 'KernelRead'), 'invalid group')
        require(ids and all(data['8'][i-1]['route'] == 'entropy' for i in ids), 'non-entropy group')
        yield name, kind, 8, ids


def render(data, name, kind, n, ids):
    lines = ['import ' + kind, 'open PaperTools.Net PaperTools.Net.Ray', *LIMITS]
    if not name.startswith('E'):
        lines.append('set_option Elab.async false')
    for i in ids:
        ds = data[str(n)][i-1]['distances']
        ray = label(n, i)
        packet = f'"../packets/{n}_{i}"'
        if kind == 'KernelRead':
            vector = str(ds) if n == 7 else str(ds).replace(' ', '')
            expr = f'fromVector {n} #{vector}'
            proof = f'by rayCheck {n} {packet}'
        elif kind == 'Geo':
            hints = metric(ds)
            expr = 'Geo.grid ' + hints
            proof = f'Geo.checked {hints} {ds} (by decide +kernel) (by decide +kernel)'
        else:
            expr = 'Grid.grid ' + metric(ds)
            proof = {'GridRead': f'by gridCheck {packet}', 'RapidRead': f'by rapidCheck {packet}',
                     'ShardRead': f'by shardCheck {packet} 192'}[kind]
        lines.extend([f'def {ray} : List NCC41.Metric := [{expr}]',
                      f'theorem {ray}_done : Done {n} {ray} := {proof}',
                      f'#print axioms {ray}_done'])
    return '\n'.join(lines) + '\n'


def inventory(data):
    items = list(groups(data))
    require(len(set(m for m, *_ in items)) == len(items), 'duplicate module name')
    for n, count in [(7, 46), (8, 3918)]:
        got = sorted(i for _, _, k, ids in items if k == n for i in ids)
        require(got == list(range(1, count+1)), f'incomplete or repeated table of order {n}')
    return items


def join(items):
    """Each leaf is a proved singleton, with the original index as its name."""
    out = ['import PositiveEight'] + ['import ' + name for name, *_ in items]
    out += ['open PaperTools.Net PaperTools.Net.Ray', *LIMITS, 'set_option Elab.async false']
    for n, title in [(7, 'sevenList'), (8, 'eightList')]:
        all_ids = sorted(i for _, _, k, ids in items if k == n for i in ids)
        names = [label(n, i) for i in all_ids]
        leaves = []
        for j in range(0, len(names), 64):
            block = names[j:j+64]
            tag = f'{title}_{j}'
            leaves.append(tag)
            out.append(f'def {tag} : List NCC41.Metric := '+tree(block,'List.append'))
            out.append(f'theorem {tag}_done : Done {n} {tag} := ' +
                       tree([x+'_done' for x in block], 'Done.append'))
        out.append(f'def {title} : List NCC41.Metric := ' + tree(leaves,'List.append'))
        out.append(f'theorem {title}_done : Done {n} {title} := ' +
                   tree([x+'_done' for x in leaves],'Done.append'))
        out.append('#print axioms '+title+'_done')
    out.append((HERE/'Conclusion.lean.in').read_text())
    return '\n'.join(out)


def validate_log(log, names):
    lines = log.splitlines()
    for name in names:
        require(lines.count(f"'{name}' depends on axioms: "+AX) == 1, 'missing or unexpected dependencies for '+name)
    require(not any('error:' in s or 'sorryAx' in s or 'trustCompiler' in s or
                    'ofReduceBool' in s for s in lines), 'error or compiler assumption')


def compile_lean(folder, module, source, env, names=(), key=None):
    src, out, log, marker = [folder/(module+ext) for ext in ['.lean','.olean','.log','.json']]
    fingerprint = sha256(source.encode()).hexdigest()
    if key is not None and all(p.exists() for p in (src,out,log,marker)):
        try:
            saved = json.loads(marker.read_text())
        except (json.JSONDecodeError, UnicodeDecodeError):
            saved = None
        if saved == [key, fingerprint, digest(out), digest(log)] and digest(src) == fingerprint:
            validate_log(log.read_text(), names)
            return
    marker.unlink(missing_ok=True)
    src.write_text(source)
    cmd = ['lean','-t','0','-j','1','-s','262144','-DwarningAsError=true','-o',out.name,src.name]
    with log.open('w') as stream:
        result = subprocess.run(cmd,cwd=folder,env=env,stdout=stream,stderr=subprocess.STDOUT)
    if result.returncode < 0:
        reason = signal.strsignal(-result.returncode) or str(-result.returncode)
        raise RuntimeError(f'Lean stopped during {module} ({reason}). '
                           f'Check {log} and retry with --jobs 1 if memory is limited.')
    require(result.returncode == 0, f'Lean failed for {module}, see {log}')
    validate_log(log.read_text(), names)
    if key is not None:
        tmp = marker.with_suffix('.json.tmp')
        tmp.write_text(json.dumps([key, fingerprint, digest(out), digest(log)]))
        tmp.replace(marker)
    print('Kernel accepted', module, len(names), flush=True)


def check_packets(root, data):
    lines = []
    for n in [7, 8]:
        for i, row in enumerate(data[str(n)], 1):
            p = root/'packets'/f'{n}_{i}'
            with p.open() as f:
                require(list(map(int,f.readline().split()[3:])) == row['distances'],
                        f'distance mismatch in {p}')
            lines.append(f'{digest(p)}  {p.name}\n')
    manifest = ''.join(lines).encode('ascii')
    require(manifest == (root/'packets'/'SHA256SUMS').read_bytes(), 'packet manifest mismatch')
    require(sha256(manifest).hexdigest() == PACKETS, 'wrong witness set')


def reject_bad_coefficient(folder, data, env):
    """The valid ray is already checked. Change one CMI weight in a separate packet."""
    bad = folder/'TestBad.packet'
    lines = (folder.parent/'packets'/'8_684').read_text().splitlines()
    row = lines[1].split()
    require(row[0] == '0', 'expected a CMI row')
    row[1] = str(int(row[1])+1)
    lines[1] = ' '.join(row)
    bad.write_text('\n'.join(lines)+'\n')
    source = render(data,'TestBad','RapidRead',8,[684])
    (folder/'TestBad.lean').write_text(source.replace('../packets/8_684', bad.name))
    cmd = ['lean','-t','0','-j','1','-s','262144','-DwarningAsError=true','TestBad.lean']
    with (folder/'TestBad.log').open('w') as stream:
        result = subprocess.run(cmd,cwd=folder,env=env,stdout=stream,stderr=subprocess.STDOUT)
    msg = (folder/'TestBad.log').read_text()
    require(result.returncode == 1 and 'error: (kernel) application type mismatch' in msg
            and 'Grid.rapidWitness' in msg, 'expected rejection by the kernel for ray 684')
    print('PASS kernel rejection of a changed CMI coefficient in ray 684')


def record(folder, data, plan):
    """Keep reproducible hashes of the source and unedited axiom reports."""
    reports = []
    rows = ['module\torder\tcount\tids\tlean_sha256\tlog_sha256']
    for module, kind, n, ids in plan:
        source = render(data,module,kind,n,ids)
        path = folder/(module+'.lean')
        log = folder/(module+'.log')
        require(path.read_text() == source, 'changed source '+module)
        require((folder/(module+'.olean')).is_file(), 'missing build '+module)
        validate_log(log.read_text(), [label(n,i)+'_done' for i in ids])
        reports.append(log.read_bytes())
        numbers = ','.join(map(str,ids))
        rows.append(f'{module}\t{n}\t{len(ids)}\t{numbers}\t{digest(path)}\t{digest(log)}')
    src, log = folder/'AllSites.lean', folder/'AllSites.log'
    require(src.read_text() == join(plan), 'changed assembly')
    require((folder/'AllSites.olean').is_file(), 'missing assembly')
    validate_log(log.read_text(), FINAL)
    rows.append(f'AllSites\t7+8\t3964\tall\t{digest(src)}\t{digest(log)}')
    (folder/'cases.txt').write_bytes(b''.join(reports))
    (folder/'results.tsv').write_text('\n'.join(rows)+'\n')
    print('Proof manifest', digest(folder/'results.tsv'))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('root', type=Path, help='directory with data and packets prepared by verify.py')
    ap.add_argument('--jobs', type=int, default=1)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--emit-only', action='store_true')
    mode.add_argument('--shard', nargs=2, type=int, metavar=('INDEX', 'COUNT'),
                      help='build one zero-based partition for later assembly')
    ap.add_argument('--fresh', action='store_true', help='ignore proof checkpoints')
    opt = ap.parse_args()
    if opt.jobs < 1:
        ap.error('--jobs must be positive')
    root = opt.root.resolve()
    data = catalog(root/'data')
    folder = root/'complete'
    folder.mkdir(exist_ok=True)
    plan = inventory(data)
    if opt.shard:
        index, count = opt.shard
        if not 0 <= index < count <= len(plan):
            ap.error('expected 0 <= INDEX < COUNT <= number of groups')
        plan = plan[index::count]
    check_packets(root,data)
    if not opt.emit_only:
        for name in ['results.tsv', 'cases.txt']:
            (folder/name).unlink(missing_ok=True)
    env = dict(os.environ)
    pin = sha256()
    if not opt.emit_only:
        # lake env can supply relative paths. Lean runs inside the build directory.
        paths = [str(Path(p).resolve()) for p in env['LEAN_PATH'].split(os.pathsep) if p]
        env['LEAN_PATH'] = os.pathsep.join([str(folder), *paths])
        pin.update(subprocess.check_output(['lean','--version']))
    for config in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
        pin.update(bytes.fromhex(digest(REPO / config)))
    for folder0 in (REPO/'lean', HERE):
        for path in sorted(folder0.rglob('*.lean')):
            pin.update(str(path.relative_to(REPO)).encode())
            pin.update(bytes.fromhex(digest(path)))
    for module in BASE:
        source = (HERE/(module+'.lean')).read_text()
        require(not BAD.search(source), 'unexpected token in '+module)
        if opt.emit_only:
            (folder/(module+'.lean')).write_text(source)
        else:
            compile_lean(folder,module,source,env)
    def worker(item):
        module, kind, n, ids = item
        source = render(data,*item)
        if opt.emit_only:
            (folder/(module+'.lean')).write_text(source)
            return
        key = pin.copy()
        for i in ids:
            p = root/'packets'/f'{n}_{i}'
            key.update(bytes.fromhex(digest(p)))
        if opt.fresh:
            (folder/(module+'.json')).unlink(missing_ok=True)
        compile_lean(folder,module,source,env,[label(n,i)+'_done' for i in ids],key.hexdigest())
    # Build the largest witness alone. It uses substantially more memory.
    for item in plan:
        if item[1] == 'ShardRead':
            worker(item)
    with ThreadPoolExecutor(max_workers=opt.jobs) as pool:
        list(pool.map(worker, (item for item in plan if item[1] != 'ShardRead')))
    if opt.emit_only:
        (folder/'AllSites.lean').write_text(join(plan))
        return
    if opt.shard:
        # Transfer only this partition. The full run rebuilds BASE and AllSites.
        files = [f'{module}.{ext}\n' for module, *_ in plan
                 for ext in ('lean', 'olean', 'log', 'json')]
        (root/'shard-files.txt').write_text(''.join(files))
        print(f'Checked {len(plan)} groups in shard {index + 1}/{count}')
        return
    reject_bad_coefficient(folder,data,env)
    compile_lean(folder,'AllSites',join(plan),env,FINAL)
    record(folder,data,plan)
    print((folder/'AllSites.log').read_text())
    print('PASS kernel tables and physical routing equivalence (46 + 3918)')

if __name__ == '__main__':
    main()
