from pathlib import Path
d=Path('maxdet-27-29/research/Six29')
src=d.parent/'Types29'
s=(src/'Basic.lean').read_text().split('def s320')[0].replace('Types29','Six29').replace('Five-class','Six-class').replace('Fin 5','Fin 6').replace('Sq 5','Sq 6')
for i,line in enumerate(open("work/types29/list.txt")):
 A=list(map(int,line.split())); es=iter(A[7:])
 G=[[int(k==l) for l in range(6)]for k in range(6)]
 for k in range(6):
  for j in range(k):G[k][j]=G[j][k]=next(es)
 s+=f'def s{i:02d} : J → ℤ := !['+','.join(map(str,A[1:7]))+']\n'
 s+=f'def C{i:02d} : Sq 6 :=\n  !!['+';\n     '.join(','.join(map(str,g))for g in G)+']\n\n'
(d/'Basic.lean').write_text(s+'end Six29\n')
