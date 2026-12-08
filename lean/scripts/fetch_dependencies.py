"""Fetch the pinned public Bendixson–Dulac sources for private local compilation."""
from pathlib import Path, PurePosixPath
from tempfile import TemporaryDirectory
import argparse
import shutil
import tarfile
from urllib.request import urlopen

PINS = [('bendixson','bendixson-dulac-theorem','16f0d4e2853f3ed7ef721aabbc8f2bb8b5183ef3','BendixsonDulac'),
        ('poincare','poincare-bendixson-theorem','4f1aacd162dc712ef54a9630d6b67cd0d92d9360','PoincareBendixson')]
ROOT = Path(__file__).resolve().parents[1]
opts = argparse.ArgumentParser()
opts.add_argument('--archive', type=Path, help='Use a previously fetched tarball')
opts.add_argument('--poincare-archive', type=Path, help='Use a previously fetched Poincaré–Bendixson archive')
args = opts.parse_args()
def install(name,repo,REV,namespace,archive):
    URL = f'https://codeload.github.com/TuriMath/{repo}/tar.gz/{REV}'
    dest = ROOT / '.upstream' / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    marker = dest / '.perko-revision'
    if marker.is_file() and marker.read_text().strip() == REV:
        print(f'Pinned {repo} source is available.')
        return
    with TemporaryDirectory(dir=dest.parent) as tmp:
        tmp = Path(tmp)
        if archive is None:
            archive = tmp / 'source.tar.gz'
            with urlopen(URL, timeout=45) as inp, archive.open('wb') as out:
                shutil.copyfileobj(inp, out)
        src = tmp / 'unpacked'
        src.mkdir()
        with tarfile.open(archive, 'r:gz') as tf:
            for ent in tf:
                path = PurePosixPath(ent.name)
                if path.is_absolute() or '..' in path.parts or not path.parts or path.parts[0] != repo + '-' + REV:
                    raise ValueError('Unexpected archive member')
                rel = PurePosixPath(*path.parts[1:])
                if ent.isfile() and (rel.parts[:1] == ('Theorems',) or str(rel) in ('lean-toolchain','README.md')):
                    to = src.joinpath(*rel.parts)
                    to.parent.mkdir(exist_ok=True, parents=True)
                    with tf.extractfile(ent) as inp, to.open('wb') as out:
                        shutil.copyfileobj(inp, out)
        if (src/'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.36.0':
            raise ValueError('Unexpected Lean version')
        if not (src/'Theorems'/namespace/'Proof.lean').is_file():
            raise ValueError('No upstream theorem')
        if dest.exists():
            # Never overwrite a dependency with unrecorded local edits.
            for f in src.rglob('*'):
                if f.is_file() and (not (dest/f.relative_to(src)).is_file() or
                                    (dest/f.relative_to(src)).read_bytes() != f.read_bytes()):
                    raise SystemExit(f'Existing source differs; preserve or move {dest} first')
        else:
            src.rename(dest)
        marker.write_text(REV + '\n')
        print('Installed ' + URL)

for pin, arc in zip(PINS, (args.archive, args.poincare_archive)):
    install(*pin, arc)

# Both upstream archives vendor exactly the same Jordan proof under two Lake
# paths but with the same Lean declaration names. Check all files before
# making PoincareBendixson use the first copy. No proof bodies are changed.
a = ROOT / '.upstream/bendixson/Theorems/BendixsonDulac/Jordan'
b = ROOT / '.upstream/poincare/Theorems/PoincareBendixson/Jordan'
old = 'Theorems.PoincareBendixson.Jordan'
new = 'Theorems.BendixsonDulac.Jordan'
files = {p.relative_to(a) for p in a.rglob('*.lean')}
if not files or files != {p.relative_to(b) for p in b.rglob('*.lean')}:
    raise SystemExit('Upstream Jordan module lists do not match')
for rel in files:
    if (a/rel).read_text() != (b/rel).read_text().replace(old,new):
        raise SystemExit(f'Upstream Jordan proof differs in {rel}')
p = b.parent/'Lemmas/SectionJordan.lean'
s = p.read_text()
old_import = 'import '+old+'.Proof'
new_import = 'import '+new+'.Proof'
if old_import in s.splitlines() and new_import not in s.splitlines():
    p.write_text(s.replace(old_import,new_import))
elif new_import not in s.splitlines() or old_import in s.splitlines():
    raise SystemExit('Unexpected Lemmas/SectionJordan import')
print(f'Checked {len(files)} identical Jordan modules; both dependencies use one copy.')
