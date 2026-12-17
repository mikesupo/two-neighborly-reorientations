"""Offline verification for Counting 2-neighborly reorientations, release 1.0.
Python 3.10+ standard library. Use --lean for the formal build and --full
for the extended, deliberately slower, independent arithmetic checks.
"""
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ORDER = """PaperII BlockingSets QuillCircle QuillCost QuillTwo QuillGaps QuillMarks QuillCount
QuillUpper QuillLow QuillMid QuillTotal QuillBall QuillBallCount QuillSubseq QuillPositions
QuillCircuits QuillPaper""".split()

def require(ok, msg):
    if not ok:
        raise SystemExit("FAIL: " + msg)

def check_files():
    lines = (ROOT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines()
    seen = set()
    for line in lines:
        digest, name = line.split('  ', 1)
        p = ROOT / name
        require(name not in seen and p.is_file() and p.resolve().is_relative_to(ROOT), name)
        require(hashlib.sha256(p.read_bytes()).hexdigest() == digest, 'digest for ' + name)
        seen.add(name)
    required = {x+'.lean' for x in ORDER} | {'replay.py', 'lean-toolchain', 'expected/axioms.txt'}
    for name in ('CheckCounts','check_circuits','final_checks'):
        required.update({'checks/'+name+'.py','expected/'+name+'.txt'})
    require(required <= seen, "missing manifest entries")
    print(f"Verified SHA-256 for {len(seen)} files.", flush=True)

def call(args, directory):
    res = subprocess.run(args, env=dict(os.environ, LEAN_PATH=str(directory)),
                         cwd=directory, capture_output=True, encoding="utf-8")
    require(not res.returncode and not res.stderr, ' '.join(args) + '\n' + res.stdout + res.stderr)
    return res.stdout.splitlines()

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', nargs='?', const='lean', metavar='PATH',
                        help='compile all modules with Lean 4.19.0 (optional executable path)')
    parser.add_argument('--full', action='store_true', help='also run the extended independent checks')
    opt = parser.parse_args()
    check_files()
    with tempfile.TemporaryDirectory(prefix='quill-') as tmp:
        d = Path(tmp)
        for name in ['CheckCounts','check_circuits'] + (['final_checks'] if opt.full else []):
            lines = call([sys.executable,'-I','-X','utf8',str(ROOT/'checks'/(name+'.py'))],d)
            expected = (ROOT/'expected'/(name+'.txt')).read_text(encoding='utf-8').splitlines()
            require(lines == expected, name + ' output mismatch\n' + '\n'.join(lines))
            print(name + ': output matches',flush=True)
        if opt.lean:
            exe = shutil.which(opt.lean)
            require(exe is not None, 'Lean executable not found')
            # Preserve the basename of an elan shim when making its path absolute.
            exe = os.path.abspath(exe)
            shutil.copyfile(ROOT/'lean-toolchain', d/'lean-toolchain')
            version = call([exe,'--version'],d)[0]
            require('version 4.19.0,' in version, version)
            print(version,flush=True)
            reports = []
            for name in ORDER:
                shutil.copyfile(ROOT/(name+'.lean'),d/(name+'.lean'))
                lines = call([exe, '-o',name+'.olean',name+'.lean'],d)
                for line in lines:
                    require(line.endswith('does not depend on any axioms') or
                            re.fullmatch(r"'.+' depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)(?:, (?:propext|Classical\.choice|Quot\.sound))*\]",line),
                            'unexpected output from '+name+': '+line)
                reports.extend(lines)
                print(f'{name}: exit 0, {len(lines)} reports',flush=True)
            require(len(reports)==223 and reports==(ROOT/'expected/axioms.txt').read_text(encoding='utf-8').splitlines(),
                    'Lean dependency report mismatch')
            print('18 modules compiled. All 223 reports match.')
        else:
            print("Lean skipped. Use --lean to check the formal proofs.")
    print("PASS")
if __name__ == '__main__':
    run()
