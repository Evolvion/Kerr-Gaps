"""Rebuild the two-panel vector figure. Numerical illustration only."""
import sys
import math
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"checks"))
import regular


def mass_curve(mode):
    # The independent variable s rises from two to the first zero of pressure.
    def rhs(s,state):
        A,L = state
        inv = 1/(s*regular.K(s,A,mode))
        return (A*A-1-2*s*s)*inv,(A-s)*inv
    step = 1/1000
    y = (3.,0.)
    track = [(2.,y)]
    for i in range(1000):
        s = 2+i*step
        w = regular.step(rhs,s,y,step)
        if w[0]**2 < 1+(s+step)**2:
            break
        track.append((s+step,w))
        y = w
    else:
        raise ArithmeticError("no crossing")
    lo,hi = 0.,step
    for _ in range(50):
        delta = (lo+hi)/2
        w = regular.step(rhs,s,y,delta)
        if w[0]**2 > 1+(s+delta)**2:
            lo = delta
        else:
            hi = delta
    track.append((s+delta,w))
    c = (1-(w[0]-s-delta)**2)/2
    table = {(1,1):.484107396735,(2,1):.484228857638,(2,-1):.482210609821}
    if abs(c-table[mode])>1e-10:
        raise ArithmeticError("profile endpoint")
    points = []
    for t,(A,L) in track:
        r = math.exp(L-w[1])/c
        points.append((r,r*(1-(A-t)**2)/2))
    return points


def draw():
    ink,muted,grid = "#172B38","#415868","#D6E0E2"
    teal,ochre,plum = "#006575","#AD451C","#62428D"
    fonts = Path(reportlab.__file__).parent/"fonts"
    for name,file in (("normal","Vera.ttf"),("bold","VeraBd.ttf")):
        pdfmetrics.registerFont(TTFont(name,str(fonts/file)))
    canvas = Canvas(str(HERE/"profiles.pdf"),pagesize=(518,215),invariant=True)
    canvas.setTitle("Uniform spin quadrupole and limiting mass profiles")
    canvas.setAuthor("Jan Vorel")
    canvas.setLineJoin(1)
    canvas.setLineCap(1)

    def label(x,y,t,size=8.5,color=ink,weight="normal",anchor="left"):
        canvas.setFillColor(HexColor(color))
        canvas.setFont(weight,size)
        getattr(canvas,dict(left="drawString",center="drawCentredString",
                           right="drawRightString")[anchor])(x,y,t)

    def path(points,color=ink,width=.65,dash=()):
        canvas.setStrokeColor(HexColor(color))
        canvas.setLineWidth(width)
        canvas.setDash(list(dash))
        obj = canvas.beginPath()
        obj.moveTo(*points[0])
        for pt in points[1:]:
            obj.lineTo(*pt)
        canvas.drawPath(obj)
        canvas.setDash()

    def dot(x,y,color,open_circle=False):
        canvas.setLineWidth(1.05)
        canvas.setStrokeColor(HexColor(color))
        canvas.setFillColor(HexColor("#FFFFFF" if open_circle else color))
        canvas.circle(x,y,2.1,fill=1,stroke=1)

    low,top = 36,178
    left,right = 28,249
    x = lambda c:left+(c-.34)/(.448-.34)*(right-left)
    y = lambda q:low+(math.log(q/1.5)/math.log(65/1.5))*(top-low)
    label(1,202,"a",11,ink,"bold")
    label(left,202,"Uniform spheres",10.2,ink,"bold")
    label(left,188,"Quadrupole excess over Kerr (%)",8.6,muted)
    for t in (2,5,10,20,50):
        path([(left,y(t)),(right,y(t))],grid,.5)
        label(left-6,y(t)-2.9,str(t),8.2,muted,anchor="right")
    for t in (.34,.36,.38,.40,.42,.44):
        path([(x(t),low),(x(t),low-3)],muted)
        label(x(t),low-13,f"{t:.2f}",8.1,muted,anchor="center")
    path([(left,top),(left,low),(right,low)],muted)
    label((left+right)/2,5,"Surface compactness  M / R",8.8,ink,anchor="center")
    lim = 2.1242052548
    path([(left,y(lim)),(x(4/9),y(lim))],teal,.95,(3,2))
    label(left+6,y(lim)+5,"Limiting excess  2.1242%",8.2,teal,"bold")
    points = []
    for i in range(84):
        c = .34+i*(4/9-.34)/84
        e = 3*math.sqrt(1-2*c)-1
        z = regular.uniform(e,.006)
        points.append((x(c),y(100*(z[3]-1))))
    points.append((x(4/9),y(lim)))
    path(points,teal,1.8)
    dot(*points[-1],teal,True)
    c,_,_,Q,_,_ = regular.uniform(.5,.003)
    excess = 100*(Q-1)
    p = (x(c),y(excess))
    path([p,(p[0]+10,p[1]+13),(p[0]+17,p[1]+13)],muted,.65)
    dot(*p,teal)
    label(p[0]+20,p[1]+13,f"{excess:.1f}% excess",8.1,teal,"bold")
    label(p[0]+20,p[1]+3,"Central pressure equals",8.1)
    label(p[0]+20,p[1]-7,"the energy density",8.1)

    left,right = 289,506
    label(262,202,"b",11,ink,"bold")
    label(left,202,"Limiting shells",10.2,ink,"bold")
    label(left,188,"Enclosed mass fraction  m / M",8.6,muted)
    x = lambda r:left+(r-1.96)/.12*(right-left)
    y = lambda m:low+m*(top-low)
    for k in range(6):
        path([(left,y(k/5)),(right,y(k/5))],grid,.5)
        label(left-5,y(k/5)-2.9,f"{k/5:.1f}",8.2,muted,anchor="right")
    for r in (1.96,1.99,2.02,2.05,2.08):
        path([(x(r),low),(x(r),low-3)],muted)
        label(x(r),low-13,f"{r:.2f}",8.1,muted,anchor="center")
    path([(left,top),(left,low),(right,low)],muted)
    label((left+right)/2,5,"Areal radius  r / M",8.8,ink,anchor="center")
    for i,(mode,title,color,dash) in enumerate((
            ((2,-1),"Irrotational tide",plum,(5,2)),
            ((1,1),"Inertia",teal,()),
            ((2,1),"Static tide",ochre,(1.2,1.8)))):
        tr = [(x(r),y(m)) for r,m in mass_curve(mode)]
        path(tr,color,1.55,dash)
        dot(*tr[0],color,True)
        yp = top-10-12*i
        path([(left+5,yp),(left+21,yp)],color,1.55,dash)
        label(left+25,yp-2.7,title,7.9,color)
    canvas.showPage()
    canvas.save()


if __name__ == "__main__":
    draw()
