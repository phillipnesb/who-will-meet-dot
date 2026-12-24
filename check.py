#!/usr/bin/env python3
"""Checks the proof and this page:  python check.py

1. Lean must accept Relay.lean as it stands, and no theorem may rest on more than `propext` and `Quot.sound`,
   two of Lean's standard rules (so nothing unfinished, and no axiom of choice).
2. Lean must refuse a false version, made here by allowing one copy too many. A check that cannot fail proves nothing.
3. Every theorem the page names must exist, and the page must count them right.

Needs Python 3.8 or later and Lean through elan (https://lean-lang.org), which fetches Lean 4.14.0 the first time.
It does not notice a sentence on the page that says something other than the theorem it names. That part needs a reader."""
import os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = shutil.which('lean') or os.path.join(os.path.expanduser('~'), '.elan', 'bin', 'lean')
read = lambda name: open(os.path.join(HERE, name), encoding='utf-8').read()

def lean(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, 'Relay.lean')
        with open(path, 'w', encoding='utf-8') as f: f.write(text)
        run = subprocess.run([LEAN, path], cwd=HERE, capture_output=True, text=True, encoding='utf-8')
    return run.returncode == 0, run.stdout + run.stderr

def say(ok, what, more=''):
    print('pass ' if ok else 'FAIL ', what + ('' if ok else '\n' + more[-1500:])); return ok

source, page = read('Relay.lean'), read('README.md')
names = re.findall(r'^theorem ([\w.]+)', source, re.M)
ok, out = lean(source + ''.join(f'#print axioms Relay.{n}\n' for n in names))
used = {a.strip() for group in re.findall(r'depends on axioms: \[([^\]]*)\]', out) for a in group.split(',')}
heard = len(re.findall(r'depends on axioms|does not depend on any axioms', out))
good = say(ok and heard == len(names) and used <= {'propext', 'Quot.sound'}, f'{len(names)} theorems, resting on {sorted(used)}', out)

true_cap = '(R : Blind 0) (L : Nat) (cap : (R.holders (rounds L)).length ≤ L) :'
assert source.count(true_cap) == 1
ok, out = lean(source.replace(true_cap, true_cap.replace('≤ L)', '≤ L + 1)')))
good &= say(not ok and 'error' in out, 'one copy too many: Lean refuses it', 'Lean accepted a false version')

quoted = {w for w in re.findall(r'`(\w+_\w+)`', page)}
said = re.findall(r'(\d+) theorems', page)
good &= say(quoted <= set(names) and said and set(said) == {str(len(names))}, 'the page names and counts them right',
            f'unknown: {quoted - set(names)}; says {said}, there are {len(names)}')
sys.exit(not good)
