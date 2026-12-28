"""Run python3 docs/diagram.py > docs/rule30.svg from the repository root."""
print("""<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="328" viewBox="0 0 1200 328">
<title>Rule 30 from one live cell, generations 0 through 31</title>
<rect width="1200" height="328" rx="16" fill="#0c1b2e"/>
<rect x="343" y="19" width="9" height="289" fill="#5c4429"/>""")
row = {0}
bits = ''
for t in range(32):
    bits += str(int(0 in row))
    for i in sorted(row):
        color = '#ffbc58' if i == 0 else '#72dcdd'
        print(f'<rect x="{344+i*9}" y="{20+t*9}" width="8" height="8" fill="{color}"/>')
    row = {i for i in range(-t-1, t+2)
           if (i-1 in row) ^ ((i in row) or (i+1 in row))}
assert bits.startswith('1101110')
print("""<path stroke="#334961" stroke-width="2" d="M690 50v228"/>
<g font-family="monospace" fill="#a6c5da">
<text x="750" y="74" font-size="25" letter-spacing="3">CENTER COLUMN</text>""")
for r in range(4):
    y = 130 + 45*r
    print(f'<text x="750" y="{y}" font-size="23">t={8*r:02}</text>')
    print(f'<text x="850" y="{y}" font-size="34" letter-spacing="10" fill="#ffbc58">{bits[8*r:8*r+8]}</text>')
print('</g></svg>')
