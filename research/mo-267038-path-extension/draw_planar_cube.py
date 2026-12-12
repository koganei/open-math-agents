"""Render the integer placement certified in CubeDrawing.lean."""
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

root=Path(__file__).resolve().parent
scale=2
width,height=1260,353
image=Image.new('RGB',(width*scale,height*scale),'white')
d=ImageDraw.Draw(image)
font_dir=Path('/usr/share/fonts/truetype/dejavu')
def font(name,size):
    return ImageFont.truetype(str(font_dir/name),size*scale)
title=font('DejaVuSans-Bold.ttf',17)
label=font('DejaVuSans.ttf',13)
P=[(3,0),(1,-4),(-3,-6),(-1,-2),(-1,-4),(-3,0),(1,-2),(3,-6),(-5,0),(5,0)]
E=[(i,j+4) for i in range(4) for j in range(4) if i!=j and (i,j)!=(0,1)]+[(8,5),(0,9)]
paths=[(7,1,4,2),(7,1,6,0),(7,0,6,1)]
offsets=[(8,-8),(-7,-7),(-8,5),(7,7),(7,-7),(-8,-8),(-7,7),(8,5),(-3,8),(3,8)]
for k,path in enumerate(paths):
    origin=210+420*k
    def pos(i):
        x,y=P[i]
        return ((origin+35*x)*scale,(78-35*y)*scale)
    def text(x,y,s,face,anchor,color):
        d.text((x*scale,y*scale),s,font=face,anchor=anchor,fill=color)
    text(origin,25,f'Prescribed color {k}',title,'mt','#162638')
    selected={frozenset(e) for e in zip(path,path[1:])}
    for i,j in E:
        d.line((pos(i),pos(j)),fill='#8795a1',width=2*scale)
    for i,j in E:
        if frozenset((i,j)) in selected:
            d.line((pos(i),pos(j)),fill='#8e2848',width=5*scale)
    for i in range(10):
        x,y=pos(i)
        r=(4 if i<8 else 3)*scale
        color='#8e2848' if i in path else '#243746'
        d.ellipse((x-r,y-r,x+r,y+r),fill='white' if 4<=i<8 else color,outline=color,width=2*scale)
        dx,dy=offsets[i]
        name=f'L{i}' if i<4 else f'R{i-4}' if i<8 else 'u' if i==8 else 'v'
        text(x/scale+dx,y/scale+dy,name,label,('l' if dx>0 else 'r')+('t' if dy>0 else 'b'),'#243746')
    names=[f'L{i}' if i<4 else f'R{i-4}' for i in path]
    text(origin,325,' – '.join(names),label,'mt','#8e2848')
image.resize((width,height),Image.Resampling.LANCZOS).save(root/'planar-cube.png',optimize=True)

