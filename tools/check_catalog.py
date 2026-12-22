"""Check the local series index. Does not run Lean or check semantics."""
from pathlib import Path
import csv, hashlib, re
root=Path(__file__).resolve().parents[1]
def require(cond, msg):
    if not cond:
        raise ValueError(msg)
def local(rel):
    p=(root/rel).resolve()
    require(p.is_relative_to(root) and p.is_file(),rel)
    return p
def index(name):
    with local('catalog/'+name+'.tsv').open(encoding='utf-8-sig', newline='') as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    data={r['id']:r for r in rows}
    require(len(rows)==len(data) and rows and '' not in data,name)
    return data
papers=index('papers')
results=index('results')
for key, item in papers.items():
    local(item['entry'])
    local(item['bibliography'])
    if item.get('discussion'):
        local(item['discussion'])
for key, item in results.items():
    paper=papers[item['paper']]
    require(key.startswith(item['paper']+'.'),key)
    sources={}
    for field in ('section','proof','lean'):
        p=local(item[field])
        require(hashlib.sha256(p.read_bytes()).hexdigest()==item[field+'_sha256'],item[field])
        sources[field]=p.read_text(encoding='utf-8-sig')
    require(key in sources['proof'],key)
    ns=item['namespace']
    require('namespace '+ns in sources['lean'],ns)
    for name in item['names'].split():
        require(re.search(r'(?m)^theorem '+re.escape(name)+r'\b',sources['lean']),name)
        require('#print axioms '+name in sources['lean'],name)
    bib=local(paper['bibliography']).read_text(encoding='utf-8-sig')
    for group in re.findall(r'\\cite\{([^{}]+)\}',sources['section']):
        for cite in group.split(','):
            require('{'+cite.strip()+',' in bib,cite)
print(f'{len(papers)} paper record(s) and {len(results)} claim record(s) checked. File checks only.')
