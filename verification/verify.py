from pathlib import Path
import re, json, hashlib,collections
from lxml import html
base = Path(__file__).resolve().parent
output = base.parent
code=(output/'Point.lean').read_text()
lines=code.splitlines()
ts=re.findall(r'^(?:@\[simp\] )?theorem (\w+)',code,re.M)
names=re.findall(r"^#print axioms Point\.(\w+)",code,re.M)
logs=(base/'lean.log').read_text().splitlines()
if not __debug__: raise RuntimeError("Run Python without -O to enable all checks.")
assert len(ts)==148 and set(names)-set(ts)=={'fibreEquiv','inverseLimit','inverseHomeomorph','cylinderFibre'}
assert len(set(names))==len(names)==len(logs)==152
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b',code)
for name,line in zip(names,logs):
 m=re.fullmatch(r"'Point\."+name+r"' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
 assert m and (not m[1] or set(m[1].split(', '))<={'propext','Quot.sound','Classical.choice'}),line
print('Lean OK. 148 theorems and 4 equivalences. 152 axiom reports match names, no unapproved dependencies.')
digest=hashlib.sha256(code.encode()).hexdigest()
bridges=list(map(list,zip(*(json.loads(re.search('def '+key+' : B → A := !(.*)',code)[1]) for key in ['left','lp','right','rp']))))
graphs=[]
for lang in ['ru','en']:
 suffix='-en' if lang=='en' else ''
 src=(output/('interface'+suffix+'.html')).read_text()
 doc=html.fromstring(src.encode(), parser=html.HTMLParser(encoding='utf-8'))
 bridgeArray=re.search(r'const bridges\s*=\s*(.*?);',src,re.S)[1]
 assert json.loads(re.sub(r',\s*\]',']',bridgeArray))==bridges
 audit=(output/('Lean-check'+suffix+'.txt')).read_text()
 assert [s for s in audit.splitlines() if s.startswith("'Point.")]==logs and digest in audit
 proof=doc.xpath('//details[starts-with(@id,"th-")]')
 assert len(proof)==len(names) and set(p.get('id')[3:] for p in proof)==set(names)
 for item in proof:
  tag=item.get('id')[3:]
  assert item.find('summary').text_content()==tag,tag
  a,b=map(int,re.search(r'(\d+)–(\d+)',item.find('small').text_content()).groups())
  display=item.findall('pre')
  assert len(display)==2
  text='\n'.join(lines[a-1:b])
  assert display[0].text_content().removeprefix('\n')==text,(tag,a,b,repr(display[0].text_content()[:45]),repr(text[:45]))
  assert re.search(r'\b(?:def|theorem) '+tag+r'\b',text)
  assert display[1].text_content().removeprefix('\n')==logs[names.index(tag)]
 ids=doc.xpath('//*[@id]/@id')
 assert len(ids)==len(set(ids)),[k for k,v in collections.Counter(ids).items() if v>1]
 internal=doc.xpath('//a[starts-with(@href,"#")]/@href')
 assert all(x[1:] in ids for x in internal),[x for x in internal if x[1:] not in ids]
 local=doc.xpath('//a[not(starts-with(@href,"#")) and not(starts-with(@href,"http"))]/@href')
 assert all((output/f).is_file() for f in local),local
 tags=doc.xpath('//*[@class="redline"]')
 assert len(tags)==21
 graphs.append((ids,internal,doc.xpath('//*[@id="proofs"]//details/@id')))
 print(lang,'proofs verified exactly',len(proof),'internal links',len(internal),'targets',len(set(internal)),'ids',len(ids),'red lines',len(tags),'files',local)
assert graphs[0]==graphs[1]
assert bridges == [list(map(int, row.split())) for row in (base / "table.txt").read_text().splitlines()]
assert "fabf563a7c95a166b8d7b6efca11c8b4dc9d911f" in (output / "lakefile.toml").read_text()
print('Eight bridge rows:',bridges)
# A separate finite construction from the endpoint table. Every previous edge lifts to exactly one external edge.
g=set()
for n in range(1,8):
 v=5**n
 old=g;g=set()
 for r in range(n):
  d=n-r-1
  for pref in range(5**r):
   for i,a,j,b in bridges:
    pair=tuple(sorted((((5*pref+i)*5**d+a*((5**d-1)//4)),((5*pref+j)*5**d+b*((5**d-1)//4)))))
    assert pair[0]<pair[1]<v and pair not in g
    g.add(pair)
 assert len(g)==2*(v-1)
 assert {(a//5,b//5) for a,b in g if a//5!=b//5}==old
 adj=[[] for _ in range(v)]
 for a,b in g:adj[a].append(b);adj[b].append(a)
 found={0};todo=[0]
 while todo:
  for t in adj[todo.pop()]:
   if t not in found:found.add(t);todo.append(t)
 assert len(found)==v
 print('n',n,'V',v,'E',len(g),'cycles',len(g)-v+1)
