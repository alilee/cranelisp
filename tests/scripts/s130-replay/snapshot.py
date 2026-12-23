import json,pathlib,sys
p=pathlib.Path('.')
pathlib.Path(sys.argv[1]).write_text(json.dumps({str(f):f.read_bytes().hex() for f in sorted(p.rglob('*.cl'))},indent=2)+'\n')
