from pathlib import Path
import math,random,json
r=random.Random(274)
p=Path(__file__).parent
out=['''<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 1500 300" width="1500" height="300">
<title>FI-01 · 125 vertices, 248 edges</title>
<defs>
 <radialGradient id="sky" cx="68%" cy="50%" r="62%"><stop stop-color="#124b45"/><stop offset=".34" stop-color="#073036"/><stop offset=".72" stop-color="#03191c"/><stop offset="1" stop-color="#020e15"/></radialGradient>
 <radialGradient id="glow"><stop stop-color="#ffffca"/><stop offset=".08" stop-color="#ffdea2"/><stop offset=".32" stop-color="#eeb762" stop-opacity=".39"/><stop offset="1" stop-color="#eea456" stop-opacity="0"/></radialGradient>
 <radialGradient id="verdant"><stop stop-color="#ddfffb"/><stop offset=".12" stop-color="#a1ffeb"/><stop offset=".46" stop-color="#42f8c5" stop-opacity=".3"/><stop offset="1" stop-color="#2abdeb" stop-opacity="0"/></radialGradient>
 <linearGradient id="wave"><stop stop-color="#62ffff" stop-opacity="0"/><stop offset=".4" stop-color="#5caeae"/><stop offset=".69" stop-color="#56ffdd"/><stop offset="1" stop-color="#88ccff" stop-opacity=".2"/></linearGradient>
 <pattern id="grid" patternUnits="userSpaceOnUse" width="32" height="32"><path d="M32 0H0V32" fill="none" stroke="#77fada" stroke-width=".55" opacity=".17"/><circle r="1" fill="#6fcab3" opacity=".3"/></pattern>
 <filter id="blur" x="-50%" y="-50%" width="200%" height="200%"><feGaussianBlur stdDeviation="3"/></filter>
 <g id="flare"><ellipse rx="32" ry="25" fill="url(#glow)"/><path d="M-39 0 -2 -1 0 -24 2 -1 39 0 2 1 0 24 -2 1Z" fill="#ffe5ac" opacity=".9"/><circle r="2.8" fill="#fffdf3"/></g>
</defs>
<path fill="url(#sky)" d="M0 0H1500V300H0Z"/><path fill="url(#grid)" d="M0 0H1500V300H0Z"/>''']
add=out.append
for i in range(34):
 a=(i-17)*2.1
 add(f'<path d="M0 {185+a:.1f} C430 {460-a*1.6:.1f} 560 {-40+a:.1f} 822 {156+a*.2:.1f} S1295 {280-a*4:.1f} 1550 {26+a*2:.1f}" fill="none" stroke="url(#wave)" stroke-width=".8" opacity=".13"/>')
for i in range(900):
 x,y=r.uniform(0,1500),r.uniform(0,300)
 rad=r.choice([.42,.6,.75,1,1.3,1.7])*(r.random()*.7+.4)
 ink=r.choice(['#acfff0','#79cfbf','#fbe8bf','#fffdda'])
 add(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{rad:.2f}" fill="{ink}" opacity="{r.uniform(.12,.84):.2f}"/>')
add('<g transform="translate(1010 154)">')
for i in range(26):
 a=i/25
 add(f'<ellipse rx="{330+a*87:.1f}" ry="{51+a*32:.1f}" transform="rotate({-18+12*a:.1f})" fill="none" stroke="#7eeed8" stroke-opacity="{.08+.07*a:.2f}" stroke-width=".75"/>')
for radius,ratio,ink,opacity,dash in [(298,.51,'#67ffdc',.6,'3 9'),(274,.51,'#b3ffdb',.56,'1 0'),(263,.5,'#57d6a5',.65,'1 4'),(168,.99,'#b6f3fb',.38,'1 5'),(134,1,'#a8ffe1',.37,'1 0'),(128,1,'#fff5b4',.36,'3 6'),(98,1,'#8effec',.22,'1 0')]:
 add(f'<ellipse rx="{radius}" ry="{radius*ratio:.1f}" fill="none" stroke="{ink}" stroke-opacity="{opacity}" stroke-width=".9" stroke-dasharray="{dash}"/>')
add('<path d="M-720 0H620M0 -240V240" stroke="#7ffede" stroke-opacity=".63" stroke-width=".8"/>')
for side in [-1,1]:
 for i in range(65):
  x=side*(258+5*i);y=5 if i%5==0 else 2
  add(f'<path d="M{x} {-y}v{2*y}" stroke="#79e3d3" opacity=".48"/>')
 add(f'<rect x="{side*274-5}" y="-5" width="10" height="10" fill="#092b2f" stroke="#dbffc4"/>')
for i in range(116):
 a=math.tau*i/116;x,y=math.cos(a),math.sin(a);b=139 if i%4==0 else 136
 add(f'<path d="M{131*x:.1f} {131*y:.1f}L{b*x:.1f} {b*y:.1f}" stroke="#fdd79c" opacity=".65"/>')
bridges=[list(map(int,l.split())) for l in (p.parent/'verification/table.txt').read_text().splitlines()]
v=[(-1,0),(0,-1),(1,0),(0,1),(0,0)]
def coord(w):
 return tuple(sum((.305**i)*v[n][k]*scale for i,n in enumerate(w)) for k,scale in enumerate([153,76]))
def pt(w):return ' '.join(f'{a:.2f}' for a in coord(w))
from itertools import product
layers=[]
add('<g id="graph" stroke-linecap="round" fill="none">')
for n in range(3):
 pieces=[]
 for word in product(range(5),repeat=n):
  for i,a,j,b in bridges:
   pieces.append('M'+pt(word+(i,)+(a,)*(2-n))+'L'+pt(word+(j,)+(b,)*(2-n)))
 layers.append(len(pieces))
 add(f'<path d="{"".join(pieces)}" stroke="{["#ffe9a7","#75e5ff","#9dffda"][n]}" stroke-width="{[2.25,1.8,1.3][n]}"/>')
add('</g><use xlink:href="#graph" filter="url(#blur)" opacity=".78"/>')
assert layers==[8,40,200]
for w in product(range(5),repeat=3):
 x,y=coord(w);major=w[-1]==4;mid=major and w[-2]==4
 add(f'<g transform="translate({x:.2f} {y:.2f})"><circle r="{14 if major else 6}" fill="url(#{"glow" if major else "verdant"})"/><circle r="{3.6 if major else 1.65}" fill="{"#ffecb3" if major else "#cafff1"}"/>')
 if mid:add('<use xlink:href="#flare"/><circle r="8" fill="none" stroke="#ffe0a2" stroke-width=".85"/>')
 add('</g>')
add('<circle r="65" fill="url(#glow)"/><use xlink:href="#flare" transform="scale(1.7)"/><circle fill="#fffef0" r="5.6"/>')
for x,y,s in [(-418,46,.55),(359,-91,.76),(-297,-74,.36),(298,0,.4),(-630,-91,.44),(164,67,.25),(-98,-92,.28)]:
 add(f'<use xlink:href="#flare" transform="translate({x} {y}) scale({s})"/>')
add('</g></svg>')
(p/'fractal-interfaces.svg').write_text('\n'.join(out)+'\n')
