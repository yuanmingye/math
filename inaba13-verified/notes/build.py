#!/usr/bin/env python3
"""Create the explanatory PDF and the original vector illustrations.
Use python3 build.py [destination.pdf] [workdir]. See README.md.
"""
from pathlib import Path
from math import cos, sin, pi, sqrt, atan2
import os, shutil, subprocess, sys, tempfile
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

HERE = Path(__file__).resolve().parent
DEST = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE/'inaba13.pdf'
DEST.parent.mkdir(exist_ok=True, parents=True)
WORK = Path(sys.argv[2]).resolve() if len(sys.argv)>2 else Path(tempfile.mkdtemp(prefix='inaba13-'))
WORK.mkdir(exist_ok=True, parents=True)

ink, sub, green, pale, coral, rose, rule, sky, white = (
    '#17344A','#476478','#007565','#DDF2EB','#BC4A2F','#FCEBE2','#AEC9C8','#F2F7F9','#FFFFFF')
for name, face in [('Text','DejaVu Sans'),('Bold','DejaVu Sans:style=Bold')]:
    path = subprocess.check_output(['fc-match','-f','%{file}',face],text=True)
    pdfmetrics.registerFont(TTFont(name,path))

def page(filename,w=458,h=142):
    global c
    c = canvas.Canvas(str(WORK/(filename+'.pdf')),pagesize=(w,h),invariant=1)
    c.setTitle(filename)
    c.setLineJoin(1)
    c.setLineCap(1)

def paint(edge,fill,t):
    if edge: c.setStrokeColor(HexColor(edge))
    if fill: c.setFillColor(HexColor(fill))
    c.setLineWidth(t)

def poly(points,edge=ink,fill=None,t=1,closed=True):
    paint(edge,fill,t)
    p=c.beginPath()
    p.moveTo(*points[0])
    for a in points[1:]: p.lineTo(*a)
    if closed: p.close()
    c.drawPath(p,stroke=bool(edge),fill=bool(fill))

def line(a,b,edge=ink,t=1,dash=None):
    if dash: c.setDash(*dash)
    poly([a,b],edge,None,t,False)
    if dash: c.setDash()

def dot(x,y,r=2.4,fill=ink,edge=None,t=1):
    paint(edge,fill,t)
    c.circle(x,y,r,stroke=bool(edge),fill=bool(fill))

def text(x,y,txt,size=9,col=ink,bold=False,align='center'):
    c.setFillColor(HexColor(col))
    c.setFont('Bold' if bold else 'Text',size)
    {'center':c.drawCentredString,'left':c.drawString,'right':c.drawRightString}[align](x,y,txt)

def add(p,a,r): return (p[0]+r*cos(a),p[1]+r*sin(a))
def arc(p,r,a,b,n=40): return [add(p,a+(b-a)*j/n,r) for j in range(n+1)]
def hexagon(p,r): return [add(p,pi/6+k*pi/3,2*r/sqrt(3)) for k in range(6)]
def arrow(a,b,edge=green,t=1.2,z=4.8):
    angle=atan2(a[1]-b[1],a[0]-b[0])
    line(a,add(b,angle,z*.6),edge,t)
    poly([b,add(b,angle-.42,z),add(b,angle+.42,z)],None,edge)
def clipbox(x,y,w,h):
    c.saveState()
    p=c.beginPath()
    p.rect(x,y,w,h)
    c.clipPath(p,stroke=0)
def sep(x,h=142): line((x,4),(x,h-4),rule,.5)

# A triangular lattice, one of its fundamental domains and a Voronoi cell.
page('lattice',458,142)
for panel,(x0,x1) in enumerate(((0,221),(237,458))):
    clipbox(x0,0,x1-x0,142)
    r=36
    mid=((x0+x1)/2,71)
    for i in range(-3,4):
        for j in range(-2,3):
            a=(mid[0]+(2*i+j)*r,mid[1]+sqrt(3)*j*r)
            dot(*a,r,sky,rule,.68)
            dot(*a,1.7,sub)
    x,y=mid
    if panel==0:
        a=(x-1.5*r,y-sqrt(3)*r/2)
        # Use actual lattice vertices, including the centre.
        q=[(x-2*r,y),(x,y),(x+r,y+sqrt(3)*r),(x-r,y+sqrt(3)*r)]
        c.saveState()
        c.setFillAlpha(.5)
        poly(q,green,'#A9DECD',1.25)
        c.restoreState()
        for z in q: dot(*z,2.5,green)
        arrow(q[0],q[1],green,1.35)
        arrow(q[0],q[3],green,1.35)
        text(x-r,y-13,'(2, 0)',9,green,True)
        text(x-1.95*r,y+34,'(1, √3)',9,green,True)
        z=(x+r,y-r/sqrt(3))
        dot(*z,2.3,coral)
        line((z[0]+3,z[1]-2),(z[0]+23,z[1]-15),coral,.75)
        text(z[0]+28,z[1]-20,'p',10,coral,True,'left')
    else:
        shape=hexagon(mid,r)
        poly(shape,green,pale,1.35)
        dot(x,y,r,white,green,1.15)
        for v in shape: line(mid,v,rule,.65,(2,2))
        dot(x,y,2.4,green)
        line(mid,(x+r,y),green,1.1)
        text(x+r/2,y+4,'1',9,green,True)
        text(x-8,y-11,'O',8.5,ink,True)
        v=shape[0]
        dot(*v,2.2,coral)
        text(x+56,y+22,'2/√3',9,coral,True)
        line(mid,v,coral,.9)
        text(x,y-60,'|V| = 2√3',10,green,True)
    c.restoreState()
c.save()

# Projection towards the nearest lattice point and the common translation.
page('project',458,136)
sep(220,136)
for k in range(2):
    O=(57+230*k,52)
    r=48
    a=.55
    dot(*O,r,sky,rule,.9)
    dot(*O,2,green)
    text(O[0]-6,O[1]-11,'O',9,green,True)
    e=add(O,a,r)
    u=add(O,a,1.32*r)
    v=add(O,a,.72*r)
    w=(u[0]+73,u[1]-19)
    q=(e[0]+73,e[1]-19)
    line(O,u,sub,.9,(2,2))
    dot(*e,2.55,white,green,1.15)
    text(e[0]+2,e[1]-14,'e',10,green,True)
    if k==0:
        dot(*u,2.9,coral)
        text(u[0]+4,u[1]-13,'xᵢ',10,coral,True)
        dot(*w,2.9,ink)
        text(w[0]+9,w[1]-2,'xⱼ',10,ink,True,'left')
        arrow(u,w,ink,.95)
        text(u[0]+37,u[1]-4,'v',10,ink,True)
        arrow(u,e,coral,1.6)
    else:
        dot(*u,1.6,rule)
        arrow(u,e,green,1.1)
        arrow(e,v,green,1.4)
        dot(*v,2.5,green)
        text(v[0]-9,v[1]+6,'se',9.5,green,True)
        dot(*w,1.6,rule)
        arrow(w,q,green,1.1)
        dot(*q,2.7,ink)
        text(q[0]+9,q[1]-5,'e + v',9.5,ink,True,'left')
        arrow(e,q,ink,.9)
        text(e[0]+39,e[1]-4,'v',10,ink,True)
        arrow(q,(v[0]+73,v[1]-19),green,1.4)
        dot(v[0]+73,v[1]-19,2.5,green)
        text(v[0]+75,v[1]-34,'se + v',9.5,green,True)
c.save()

# The local graph on N_i; the edge bound is independent of this example.
page('graph',458,144)
for k in range(2):
    x,y=108+231*k,72
    z=(x,y)
    dot(*z,68,sky,rule,.65)
    dot(*z,47,white,green,.95)
    pts=[add(z,j*pi/3,38) for j in range(6)]
    for j in range(6):
        if k==0: line(z,pts[j],rule,.8)
        line(pts[j],pts[(j+1)%6],green,1.1)
    dot(*z,3.5,ink)
    text(x+7,y-3,'i',9.5,ink,True,'left')
    for j,u in enumerate(pts): dot(*u,2.9,green)
    other=[add(z,j*pi/3+pi/6,57) for j in range(6)]
    for j,v in enumerate(other):
        if k==1:
            line(pts[j],v,coral,1.1)
            line(pts[(j+1)%6],v,coral,1.1)
        dot(*v,2.9,coral)
    if k==0:
        line((x+35,103),(x+62,122),green,.74)
        text(x+65,119,'Nᵢ',10,green,True,'left')
        line((x+60,41),(x+77,31),sub,.74)
        text(x+81,26,'Mᵢ',10,sub,True,'left')
    else:
        text(x+73,y-3,'Mᵢ ∖ Nᵢ',9,coral,True,'left')
        text(x-80,y-3,'Nᵢ',9,green,True,'right')
sep(220,144)
c.save()

# Polar tiles and the exact six-sided rounding cell.
page('mesh',458,150)
o=(19,15)
for a in range(7):
    line(o,add(o,a*pi/36,211),rule,.7)
for r in (40,73,106,139,172,205):
    poly(arc(o,r,0,pi/6),rule,None,.65,False)
a,b=pi/12,pi/9
poly(arc(o,139,a,b)+arc(o,172,b,a),green,pale,1.4)
u=add(o,(a+b)/2,155.5)
dot(*u,2.8,coral)
line(u,(145,108),coral,.72)
text(141,112,'(r₀, θ₀)',9.2,coral,True)
text(8,10,'O',9,sub,True)
text(191,129,'π / 6',9,sub,True)
line((234,5),(234,145),rule,.55)
o=(348,75)
r=49
for i in range(6):
    p=add(o,pi*i/3,2*r)
    line(o,add(o,pi*i/3,1.26*r),rule,.65,(2,2))
poly(hexagon(o,r),green,pale,1.2)
for i in range(6):
    line(o,hexagon(o,r)[i],rule,.65)
    dot(*hexagon(o,r)[i],1.7,green)
dot(*o,2.6,green)
text(o[0]-10,o[1]-11,'c',10,green,True)
p=add(o,.65,.94*r)
arrow(p,o,coral,1.05)
dot(*p,2.5,coral)
text(p[0]-1,p[1]+9,'v₀',10,coral,True)
line(o,(o[0]+r,o[1]),green,.75)
text(o[0]+r+23,o[1]-3,'1/L',9,green,True)
line(o,hexagon(o,r)[1],sub,.9)
line((o[0]-3,o[1]+r*.86),(o[0]-57,o[1]+r*1.22),sub,.62)
text(o[0]-45,o[1]+r*1.3,'2/(√3 L)',9,sub,True,'right')
c.save()

# A Voronoi triangle and its one-dimensional radial integral.
page('wedge',458,145)
o=(45,72)
r=107
a=(o[0]+r,o[1]+r/sqrt(3))
b=(a[0],o[1]-r/sqrt(3))
poly([o,a,b],green,pale,1.1)
poly([o]+arc(o,r,-pi/6,pi/6),green,white,.85)
dot(*o,2,ink)
u=add(o,.37,r/cos(.37))
line(o,u,ink,1.05)
v=add(o,.37,r)
dot(*v,2.45,green)
dot(*u,2.45,coral)
text(v[0]-5,v[1]-13,'e',10,green,True)
text(u[0]+8,u[1]-3,'F(t)',9.5,coral,True,'left')
text(a[0]+9,a[1]-3,'t = 1',8.5,green,True,'left')
text(b[0]+9,b[1]-3,'t = −1',8.5,green,True,'left')
text(o[0]-7,o[1]-3,'O',9.5,ink,True,'right')
line(o,(o[0]+r,o[1]),rule,.72,(2,2))
text(o[0]+r/2,59,'1',9,sub,True)
sep(217,145)
x0,y0=238,38
scale=196
line((x0,y0),(x0+scale+12,y0),sub,.95)
xg=x0+.43*scale
xc=x0+.70*scale
for x,txt in [(x0,'0'),(xg,'G'),(xc,'TG'),(x0+scale,'1')]:
    line((x,y0-3),(x,y0+3),ink,1)
    text(x,y0-17,txt,9,ink,True)
def segment(x1,x2,y,col,txt):
    poly([(x1,y),(x1,y+22),(x2,y+22),(x2,y)],None,col)
    text((x1+x2)/2,y+8,txt,9.1,ink,True)
segment(x0,xg,49,sky,'0')
segment(xg,xc,49,rose,'≤ 12')
segment(xc,x0+scale,49,pale,'≤ 0')
text(x0,123,'u = s²',9,sub,True,'left')
xr=x0+.57*scale
line((xr,72),(xr,109),coral,1,(1.8,1.8))
text(xr,116,'R',10,coral,True)
segment(x0,xr,84,sky,'0')
segment(xr,xc,84,rose,'≤ 12')
segment(xc,x0+scale,84,pale,'0')
c.save()

# Annular transfer when a projected point is the unique farthest.
page('transfer',458,142)
for k in range(2):
    o=(72+232*k,71)
    r=52
    dot(*o,r,sky,rule,.85)
    line(o,add(o,.22,73),rule,.8,(2,2))
    a,b=.13,.77
    if not k:
        poly(arc(o,r,a,b)+arc(o,69,b,a),coral,rose,1)
        for f in (a,b): line(o,add(o,f,69),sub,.75,(2,2))
        text(177,105,'1 ≤ r < 1.027',9.4,coral,True)
        line((136,89),(173,99),coral,.7)
    else:
        poly(arc(o,37,a,b)+arc(o,r,b,a),green,pale,1.1)
        for f in (a,b): line(o,add(o,f,r),sub,.75,(2,2))
        text(402,104,'ρ ≤ s < 1',9.4,green,True)
        line((351,84),(377,99),green,.7)
    dot(*o,2.35,ink)
    text(o[0]-7,o[1]-11,'O',9,ink,True)
    e=add(o,.45,r)
    dot(*e,2.55,green)
arrow((194,71),(245,71),green,1.2,6)
c.save()

# Scoring two deep rows, then finding the angular windows of a critical pair.
page('double',458,135)
sep(255,135)
text(128,114,'g₁ ≥ g₂ ≥ ⋯ ≥ g₁₃',10,ink,True)
for j in range(13):
    x=25+15*j
    text(x,91,str(j+1),8.2,sub)
    for i in range(2):
        y=77-18*i
        bright=j>i
        poly([(x-6.9,y-7.8),(x+6.9,y-7.8),(x+6.9,y+7.8),(x-6.9,y+7.8)],
             None,(pale if i==0 else rose) if bright else sky)
        text(x,y-3,'1' if bright else ('–' if i==j else '·'),8.4,
             (green if i==0 else coral) if bright else sub,bright)
for i in range(2):
    y=74-18*i
    text(9,y,str(i+1),8.3,ink,True)
    text(227,y,'≥ '+str(12-i),8.5,green if i==0 else coral,True)
text(127,25,'S ≥ 12 + 11 = 23',10,ink,True)
o=(328,67.5)
dot(*o,52,None,rule,.95)
for i in range(6):
    theta=i*pi/3
    line(o,add(o,theta,57),rule,.72,(2,2))
    poly([o]+arc(o,59,theta-pi/72,theta+pi/72),None,pale)
    poly(arc(o,52,theta-pi/72,theta+pi/72),coral,None,3.3,False)
    dot(*add(o,theta,52),1.45,ink)
dot(*o,1.9,ink)
arrow(o,add(o,pi/3-0.04,51),green,1.1,5)
line((381,71),(399,87),coral,.85)
text(416,94,'1/72',10,coral,True)
text(417,50,'6 × 1/72',9.6,sub)
text(417,33,'= 1/12',10,green,True)
c.save()

# Two inequivalent deep holes of a triangular fundamental parallelogram.
page('holes',458,146)
sep(244,146)
a=(13,13)
u=69
p=[a,(a[0]+2*u,a[1]),(a[0]+3*u,a[1]+sqrt(3)*u),(a[0]+u,a[1]+sqrt(3)*u)]
poly(p,None,sky)
c.saveState()
path=c.beginPath()
path.moveTo(*p[0])
for pt in p[1:]: path.lineTo(*pt)
path.close()
c.clipPath(path,stroke=0)
for pt in p: dot(*pt,u,white,rule,.8)
c.restoreState()
poly(p,sub,None,.85)
line(p[1],p[3],rule,.7,(3,2))
for pt in p: dot(*pt,2.3,ink)
for k in [1,2]:
    x=a[0]+k*u
    y=a[1]+k*u/sqrt(3)
    dot(x,y,.08*u,rose,coral,1)
    dot(x,y,1.4,coral)
    dx,dy=(17,-19) if k==1 else (-17,19)
    line((x+dx*.31,y+dy*.31),(x+dx,y+dy),coral,.7)
    text(x+dx+(6 if k==1 else -9),y+dy-3,'h' if k==1 else '−h',10,coral,True)
text(12,25,'0',9,sub,True)
text(221,116,'3h',9,sub,True)
h=(320,73)
dot(*h,54,rose,coral,1)
z=(354,69)
for j in [-1,1]:
    end=(z[0]+j*21,z[1]+j*23)
    line(z,end,green,1.6)
    dot(*end,2.7,green)
line(h,z,sub,.9,(2,2))
dot(*h,2.3,coral)
text(h[0]-10,h[1]+5,'h',9.3,coral,True)
dot(*z,2.6,ink)
text(z[0]+6,z[1]-12,'z',10,ink,True)
line(h,(h[0],h[1]+54),coral,.8,(2,2))
text(302,98,'0.08',9.1,coral,True)
line((366,80),(393,64),green,.75)
text(420,56,'≤ 0.0475',9.6,green,True)
text(391,97,'y − k',9,green,True)
text(330,31,'x',9,green,True)
c.save()

# Four guaranteed levels as a function of the angular offset.
page('windows',458,135)
ox,oy=56,20
dx,dy=73,4760
for i in range(5):
    y=oy+dy*.005*i
    line((ox,y),(ox+dx*4.6,y),rule,.45,(2,2))
    text(ox-7,y-3,'0' if i==0 else f'{.005*i:.3f}',8,sub,False,'right')
for i,height in enumerate((.0192,.0133,.0083,.0045)):
    x=ox+dx*i
    y=oy+dy*height
    poly([(x,oy),(x,y),(x+dx,y),(x+dx,oy)],None,(pale if i%2==0 else sky))
    line((x,y),(x+dx,y),green,1.6)
    line((x+dx,oy),(x+dx,y),rule,.75,(2,2))
    dot(x+dx,y,1.8,green)
    text(x+.5*dx,y+5,f'{height:.4f}',8.5,green,True)
    text(x+dx,5,f'{.003*(i+1):.3f}',8,sub)
arrow((ox,oy),(ox+dx*4.67,oy),ink,1)
arrow((ox,oy),(ox,129),ink,1)
text(ox-1,5,'0',8,sub)
text(408,16,'w',11,ink,True)
text(24,122,'P(H | θ)',8.5,ink,True)
c.save()

# Counting the unordered pairs with at least one deep endpoint.
page('many',458,132)
sep(230,132)
for i in range(5):
    x=27+44*i
    if i<4: arrow((x+12,75),(x+32,75),green if i<3 else sub,1.25,5)
    dot(x,75,10,rose if i<4 else sky,coral if i<4 else sub,1)
    text(x,72,str(i+1),9,coral if i<4 else sub,True)
    if i<3: dot(x,54,2.8,green)
line((27,96),(159,96),coral,.85)
for x in (27,159): line((x,92),(x,96),coral,.85)
text(93,103,'k = 4',10,coral,True)
text(71,32,'J = 3',10,green,True)
text(71,14,'5J = 15',9,green,True)
for i in range(13):
    for j in range(13):
        x=246+8.7*j
        y=115-8.7*i
        if j == i:
            dot(x,y,1.1,rule)
        if j <= i: continue
        fill=coral if i<4 and j<4 else (green if i<4 else '#D4E4EB')
        poly([(x-3.65,y-3.65),(x-3.65,y+3.65),(x+3.65,y+3.65),(x+3.65,y-3.65)],None,fill)
text(403,105,'6 + 36',10,ink,True)
text(403,89,'= 42',10,ink,True)
text(403,50,'42 − 12',10,ink,True)
text(403,33,'= 30',10,ink,True)
c.save()

env=dict(os.environ,TEXINPUTS=str(WORK)+os.pathsep+str(HERE)+os.pathsep+os.environ.get('TEXINPUTS',''))
env.setdefault('SOURCE_DATE_EPOCH','1797465600')
for i in range(2):
    with (WORK/f'compile{i+1}.log').open('w') as out:
        subprocess.run(['xelatex','-halt-on-error','-interaction=nonstopmode',
                        '-output-directory='+str(WORK),str(HERE/'proof.tex')],
                       check=True,stdout=out,stderr=subprocess.STDOUT,cwd=WORK,env=env)
shutil.copyfile(WORK/'proof.pdf',DEST)
print('PDF', DEST)
print('Work files', WORK)
