#!/usr/bin/env python3
"""Check old project archives supplied by the researcher. No old files are bundled or executed."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
from io import BytesIO
import json,re,subprocess,sys
NAMES=['Quantum-Research-Complete.zip','Project-Omega-Complete-Expanded.zip','Project-Omega-Archive-Comparison.zip']
def readzip(raw,name):
    z=ZipFile(BytesIO(raw))
    parts={}
    out={'name':name,'sha256':sha256(raw).hexdigest(),'files':parts}
    for path in sorted(z.namelist()):
        if path.endswith('/'):continue
        r=z.read(path)
        v={'sha256':sha256(r).hexdigest(),'bytes':len(r)}
        if path.endswith('.zip'): v['nested']=readzip(r,path)
        else:
            if path.endswith('.pdf') and r:
                r=subprocess.run(['pdftotext','-layout','-','-'],input=r,capture_output=True,check=True).stdout
            s=r.decode('utf-8','replace')
            v['textchars']=len(s)
            for tag,pattern in [('programming','programm(?:ing|able)|unitary (?:storage|retrieval)|PSAR'),('clock','timing|clock|jitter'),('control','batter(?:y|ies)|energy.conserv'),('precision','precision|metrolog'),('bound','entangl|secret key|NPT')]:
                c=len(re.findall(pattern,s,re.I))
                if c:v[tag]=c
        parts[path]=v
    return out
if __name__=='__main__':
    root=Path(sys.argv[1])
    print(json.dumps([readzip((root/name).read_bytes(),name) for name in NAMES],indent=2,sort_keys=True))

