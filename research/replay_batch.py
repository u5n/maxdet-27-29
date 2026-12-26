#!/usr/bin/env python3
"""Replay a topologically ordered family of Lean 4.36.0 modules.

This optional, memory-saving alternative keeps one external import
environment for the whole family. It refuses to start if any replay
target is already in that environment. The kernel receives one
constant map for every target in order, via Kernel.Environment.replay.
For a fresh-process check of each module use check.py --replay.
"""
import argparse,os,subprocess,tempfile,time
from pathlib import Path
import check

def make_program(src):
    marker='unsafe def replayFromImports (module : Name) : IO Unit := do'
    header,rest=src.split(marker,1)
    read=rest.split('  let (_, s) ← importModulesCore')[0]
    if 'let (mod, _)' not in read or 'env.toKernelEnv.replay newConstants' not in src:
        raise ValueError('unexpected LeanChecker')
    return header+'''
unsafe def loadTarget (module : Name) :
    IO (Array Import × Std.HashMap Name ConstantInfo) := do'''+read+'''
  let mut data : Std.HashMap Name ConstantInfo := {}
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    data := data.insert name ci
  return (mod.imports, data)

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.toArray.map String.toName
  let mut imports : Array Import := #[]
  let mut jobs := #[]
  for name in names do
    let (deps, data) ← loadTarget name
    for d in deps do
      if !names.contains d.module && !imports.any (fun old => old.module == d.module) then
        imports := imports.push d
    jobs := jobs.push data
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  for name in names do
    if env.header.moduleNames.contains name then
      throw <| IO.userError s!"replay target already imported: {name}"
  IO.println s!"external environment loaded, {imports.size} direct imports, {names.size} targets"
  (← IO.getStdout).flush
  let mut kernel := env.toKernelEnv
  for name in names, data in jobs do
    let before ← IO.monoMsNow
    kernel ← kernel.replay data
    let elapsed := (← IO.monoMsNow) - before
    IO.println s!"passed {name} {data.size} entries {elapsed}ms"
    (← IO.getStdout).flush
  IO.println s!"batch passed {names.size}"
  env.freeRegions
'''

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dest',type=Path,default=check.HERE/'.build')
    ap.add_argument('--group',nargs='+',default=[])
    ap.add_argument('--with-deps',action='store_true')
    ap.add_argument('--modules',type=Path,help='One module per line in dependency order')
    ap.add_argument('--count',type=int)
    ap.add_argument('--from-module')
    ap.add_argument('--list',action='store_true')
    a=ap.parse_args()
    baseline=check.load_source('closure',check.SUPP/'Closure/check.py')
    roots,parents,sha=check.files(baseline)
    mods=check.order(parents,a.group,a.with_deps) if not a.modules else a.modules.read_text().split()
    if a.from_module:mods=mods[mods.index(a.from_module):]
    if a.count is not None:mods=mods[:a.count]
    if not mods or len(set(mods))!=len(mods): raise ValueError('empty or duplicate targets')
    for i,m in enumerate(mods):
        if any(d in mods[i:] for d in parents[m]):raise ValueError('invalid order: '+m)
        check.info('source_SHA256='+sha[m],m)
    if a.list:return
    env=dict(os.environ)
    env['LEAN_PATH']=str(a.dest.resolve())+os.pathsep+env.get('LEAN_PATH','')
    env['LEAN_NUM_THREADS']='1'
    prefix=Path(subprocess.check_output(['lean','--print-prefix'],env=env,text=True).strip())
    version=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
    if 'version 4.36.0,' not in version:raise ValueError(version)
    check.info(check.utc(),version)
    t=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        script=Path(tmp)/'Batch.lean'
        script.write_text(make_program((prefix/'src/lean/LeanChecker.lean').read_text()))
        subprocess.run(['lean','-j1','--run',str(script),*mods],env=env,check=True)
    check.info(check.utc(),'batch replay completed',len(mods),'elapsed',round(time.monotonic()-t,2))
if __name__=='__main__':main()
