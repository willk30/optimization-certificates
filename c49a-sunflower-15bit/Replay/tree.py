"""Reconstruct the exact Lean data from 16 plain edge lists."""
from pathlib import Path

def source(groups):
    lines = ['import States', 'import C49a.Sound', '', 'namespace Walk49.Data',
             'open C49aSunflower.Trie', '', 'def n0 : T := .nil', 'def n1 : T := .tip']
    pairs = {}
    def visit(xs, depth):
        if not xs:
            return 0
        if depth == 0:
            assert xs == [0]
            return 1
        a,b = [visit([x>>1 for x in xs if x&1 == i], depth-1) for i in (0,1)]
        if (a,b) not in pairs:
            idx = len(pairs)+2
            lines.append(f'def n{idx} : T := .fork n{a} n{b}')
            pairs[a,b] = idx
        return pairs[a,b]
    ids = ['n'+str(visit(g,15)) for g in groups]
    rows = ['!['+', '.join(ids[i:i+4])+']' for i in range(0,16,4)]
    lines += ['', 'def edge : State → State → T :=', '  !['+',\n    '.join(rows)+']', '', 'end Walk49.Data']
    return '\n'.join(lines)+'\n'

def read():
    root=Path(__file__).resolve().parent
    return [list(map(int, (root/f'{i}.txt').read_text().split())) for i in range(16)]

if __name__ == '__main__':
    print(source(read()),end='')
