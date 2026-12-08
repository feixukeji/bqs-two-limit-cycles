"""Check the assembled project, documented direct admissions and kernel axiom closure.

usage: python3 scripts/verify.py [--scan-only] [--fresh]
  --scan-only  only run the source scan (no Lean)
  --fresh      additionally replay Perko.Paper and all its imports, Mathlib included,
               with `leanchecker --fresh` (about 25 minutes)
"""
import argparse, pathlib, re, subprocess
opts = argparse.ArgumentParser()
opts.add_argument('--scan-only', action='store_true')
opts.add_argument('--fresh', action='store_true')
args = opts.parse_args()
root = pathlib.Path(__file__).resolve().parents[1]
sources = [root/'Perko.lean', *sorted((root/'Perko').glob('*.lean'))]
assembly = (root/'Perko.lean').read_text()
for src in sources[1:]:
    if not re.search(r'^import Perko\.'+re.escape(src.stem)+r'\s*$', assembly, re.M):
        raise SystemExit('Missing from default build: '+str(src))
upstream = sorted((root/'.upstream').rglob('*.lean'))
if not upstream:
    raise SystemExit('No .upstream sources; run scripts/fetch_dependencies.py first')
# The revised project allows no direct mathematical admissions in any module.
expected = {}
found=[]
# Words that can introduce an unchecked trust boundary: proof holes, new axioms or
# opaque constants, code trusted by the compiler, kernel switches, and metaprograms
# that could add declarations or fake command output.
# Command keywords (never part of a dotted name) and API names (caught also when dotted).
KEYWORDS = re.compile(r'(?<![\w.])(?:admit|axiom|opaque|unsafe|partial|run_cmd|run_elab|run_meta|'
                      r'elab|elab_rules|macro_rules|syntax|initialize|builtin_initialize)(?!\w)')
APINAMES = re.compile(r'(?<!\w)(?:sorryAx|native_decide|implemented_by|extern|ofReduceBool|ofReduceNat|'
                      r'trustCompiler|skipKernelTC|addDecl|addAndCompile|Environment|debug)(?!\w)')
MACRO = re.compile(r'(?<![\w.])macro(?![\w])')
IMPORT_META = re.compile(r'^\s*import\s+(?:Lean|Lake)(?:\.|\s|$)')
# The only metaprogram in the project: a tactic abbreviation in the sharpness proof.
ALLOWED_MACROS = {('SharpnessPolynomial.lean', 'macro "expand_coeff" : tactic =>')}
# Strip nested comments, strings and character literals before scanning. Report
# direct proof holes, distinct from declarations that rely on a hole transitively.
def decomment(s):
    i=0; depth=0; string=False; chars=list(s)
    while i<len(s):
        if not depth and not string and s.startswith('--',i):
            j=s.find('\n',i); j=len(s) if j==-1 else j
            chars[i:j]=' '*(j-i); i=j; continue
        if not string and s.startswith('/-',i): depth+=1; chars[i:i+2]='  ';i+=2;continue
        if depth and s.startswith('-/',i): depth-=1;chars[i:i+2]='  ';i+=2;continue
        if depth: chars[i]='\n' if s[i]=='\n' else ' '; i+=1; continue
        if not string:
            m=re.match(r"'(?:\\.|[^\\'\n])'", s[i:i+5])
            if m and (i==0 or not (s[i-1].isalnum() or s[i-1] in '_.!?\'')):
                n=len(m.group(0)); chars[i:i+n]=' '*n; i+=n; continue
        if string and s[i]=='\\': chars[i:i+2]='  ';i+=2;continue
        if s[i]=='"': string=not string;chars[i]=' ';i+=1;continue
        if string: chars[i]='\n' if s[i]=='\n' else ' '
        i+=1
    if string or depth:
        raise SystemExit('Unterminated string or comment while scanning')
    return ''.join(chars)
scanned=0
for src in [*sources, *sorted((root/'OAI').rglob('*.lean')), *upstream, *sorted((root/'validation').glob('*.lean'))]:
    name=None; scanned+=1
    rel=src.relative_to(root)
    text=src.read_text(); raw=text.splitlines()
    for i,line in enumerate(decomment(text).splitlines(),1):
        m=re.match(r'^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)',line)
        if m: name=m[1]
        if src.parent.name=='validation':
            # audit files may print axioms and use the Lean API, but must not
            # contain proof holes or declare axioms
            if re.search(r'(?<![\w.])(?:sorry|admit|axiom|native_decide|ofReduceBool)(?!\w)',line):
                raise SystemExit(f'Unexpected trust boundary in {rel}:{i}')
            continue
        if KEYWORDS.search(line) or APINAMES.search(line) or IMPORT_META.search(line):
            raise SystemExit(f'Unexpected trust boundary in {rel}:{i}: {line.strip()}')
        if MACRO.search(line) and (src.name, raw[i-1].strip()) not in ALLOWED_MACROS:
            raise SystemExit(f'Unexpected macro in {rel}:{i}: {line.strip()}')
        if re.search(r'(?<!\w)sorry(?!\w)',line):
            found += [(src.name,name)]; print(f'DIRECT {rel}:{i} {name}',flush=True)
if sorted(found)!=sorted(expected.items()):
    raise SystemExit(f'Admission list changed: {found}')
print(f'Source scan passed: {scanned} files (Perko, OAI, .upstream, validation).',flush=True)
if args.scan_only:
    raise SystemExit(0)
cmds=[['lake','env','lean','--version'],['lake','build'],['lake','env','lean','validation/Audit.lean'],
      ['lake','env','lean','validation/AdmissionDependencies.lean']]
if args.fresh:
    cmds.append(['lake','env','leanchecker','--fresh','Perko.Paper'])
for cmd in cmds:
    subprocess.run(cmd,cwd=root,check=True)
print('All project and audit commands exited 0. Checked source with ZERO direct admissions.',flush=True)
