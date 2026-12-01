"""Regenerate the vector figures with Python and ReportLab."""
from pathlib import Path
from math import hypot, log, pi, sqrt
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).resolve().parent
teal, rust, navy, grey = map(HexColor, ['#006D77', '#A64619', '#193952', '#85949D'])
c = Canvas(str(root / 'Detection.pdf'), pagesize=(340,120))
for cx, radius, label in [(78,20,'Smaller radius: 4 sites'), (260,46,'Larger radius: 12 sites')]:
    c.setStrokeColor(teal)
    c.circle(cx,64,radius)
    for x in [-42,-14,14,42]:
        for y in [-42,-14,14,42]:
            c.setFillColor(rust if hypot(x,y)<=radius else grey)
            c.circle(cx+x,64+y,2.6,stroke=0,fill=1)
    c.setStrokeColor(navy)
    c.line(cx-3,61,cx+3,67)
    c.line(cx-3,67,cx+3,61)
    c.setFillColor(navy)
    c.setFont('Helvetica',10)
    c.drawCentredString(cx,4,label)
c.save()

c = Canvas(str(root / 'Rates.pdf'), pagesize=(350,136))
c.setFont('Helvetica',9)
c.setFillColor(navy)
c.drawString(32,122,'Negative log of the leading term (larger means smaller error)')
def point(s,y):
    return 35+(s-4)*11, 20+y*1.65
c.setStrokeColor(grey)
c.line(35,20,266,20)
c.line(35,20,35,110)
for s in [4,8,12,16,20,24]:
    x,_=point(s,0)
    c.drawCentredString(x,9,str(s))
for y in [0,20,40]:
    _,h=point(4,y)
    c.drawRightString(30,h-3,str(y))
c.drawString(269,9,'log-gain spread')
for label,color,rate in [('Lognormal',teal,lambda s:s*s/16+log(s*sqrt(pi)/2)),
                         ('Weibull',rust,lambda s:s*sqrt(6)*log(2)/(2*pi))]:
    path=c.beginPath()
    for i in range(201):
        s=4+i/10
        x,y=point(s,rate(s))
        (path.lineTo if i else path.moveTo)(x,y)
    c.setStrokeColor(color)
    c.setLineWidth(2)
    c.drawPath(path)
    c.setFillColor(color)
    c.drawString(x+5,y-2,label)
c.save()
