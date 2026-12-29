#!/usr/bin/env python3
"""Checks the proofs and this page:  python check.py

1. Lean must accept Relay.lean as it stands, and no theorem may rest on more than `propext` and `Quot.sound`,
   two of Lean's standard axioms (so nothing unfinished, and no axiom of choice).
2. Challenge.lean, the page for readers, must say word for word what Relay.lean proves, and `lake comparator` must be
   asked about all of its claims.
3. Lean must refuse two false versions: the second claim with one person fewer, the third with one person more.
   A check that cannot fail proves nothing.
4. Every theorem the page names must exist, and the page must count them right.

Needs Python 3.8 or later and Lean (https://lean-lang.org). It takes the `lean` it finds, 4.14.0 or 4.36.0; with elan,
`python check.py 4.14.0` asks for that version. The same proof can rest on the axiom of choice in 4.36.0 and not in
4.14.0, so for that point trust the later one. It compares words: a trick that gives the same words another meaning
(a hidden `variable`, say) is for `lake comparator` to catch. Nor does it notice a sentence that says something other
than the theorem it names. That part needs a reader."""
import os, re, shutil, subprocess, sys, tempfile
sys.stdout.reconfigure(errors='backslashreplace')  # a console that cannot print a sign gets its number
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = [shutil.which('lean') or os.path.join(os.path.expanduser('~'), '.elan', 'bin', 'lean')]
LEAN += [f'+leanprover/lean4:v{version}' for version in sys.argv[1:2]]
read = lambda name: open(os.path.join(HERE, name), encoding='utf-8').read()

def lean(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, 'Relay.lean')
        with open(path, 'w', encoding='utf-8') as f: f.write(text)
        run = subprocess.run(LEAN + [path], cwd=HERE, capture_output=True, text=True, encoding='utf-8')
    return run.returncode == 0, run.stdout + run.stderr

def say(ok, what, more=''):
    print('pass ' if ok else 'FAIL ', what + ('' if ok else '\n' + more[-1500:])); return ok

source, claims, page = read('Relay.lean'), read('Challenge.lean'), read('README.md')
print(subprocess.run(LEAN + ['--version'], cwd=HERE, capture_output=True, text=True).stdout.strip())
names = re.findall(r'^theorem ([\w.]+)', source, re.M)
ok, out = lean(source + ''.join(f'#print axioms Relay.{n}\n' for n in names))
used = {a.strip() for group in re.findall(r'depends on axioms: \[([^\]]*)\]', out) for a in group.split(',')}
heard = len(re.findall(r'depends on axioms|does not depend on any axioms', out))
good = say(ok and heard == len(names) and used <= {'propext', 'Quot.sound'}, f'{len(names)} theorems, resting on {sorted(used)}', out)

bare = lambda text: re.sub(r'(?s)/-.*?-/', '', text)
parts = lambda text: [part.strip() for part in bare(text).split('\n\n') if part.strip()]
claim = lambda part: part.split(':=')[0] if part.startswith('theorem') else part  # without the proof
said = [part for part in parts(claims) if part not in ('namespace Relay', 'end Relay')]
lost = [part for part in said if claim(part) not in map(claim, parts(source))]
lost += set(re.findall(r'^theorem (\w+)', claims, re.M)) ^ set(re.findall(r'"Relay\.(\w+)"', read('comparator.json')))
good &= say(len(said) == 9 and not lost, 'four definitions and five claims, word for word the ones proved', '\n\n'.join(lost))

for true, false in [('(people : L + 2 ≤ n)', '(people : L + 1 ≤ n)'), ('(people : n ≤ L + 1)', '(people : n ≤ L + 2)')]:
    assert source.count(true) == 1
    ok, out = lean(source.replace(true, false))
    good &= say(not ok and 'error' in out, f'made false, with {false}: Lean refuses it', 'Lean accepted a false version')

quoted, counts = set(re.findall(r'`(\w+_\w+)`', page)), re.findall(r'(\d+) theorems', page)
good &= say(quoted <= set(names) and set(counts) == {str(len(names))}, 'the page names and counts them right',
            f'unknown: {quoted - set(names)}; says {counts}, there are {len(names)}')
sys.exit(not good)
