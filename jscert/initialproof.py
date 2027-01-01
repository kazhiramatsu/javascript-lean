import re
from routes import *
s=Path('JInitial.lean').read_text()
o=s[s.index('private def initial0'):s.index('def initial :=')].replace('initial','shadow')
with open('JInitialProof.lean','w') as f:
 def p(x): print(x,file=f)
 p('import JStoreProof\n'+ns+'open Values Objects\n'+o)
 for i in range(74):
  d=re.search('private def shadow'+str(i)+' := (.*)',o)[1]
  p(f'theorem object_{i} : IsObj shadow{i} := by\n  unfold shadow{i}')
  if i==0:p('  apply IsObj.modified\n  apply IsObj.slots\n  case hx => simp [present,rootLex,globalEnv,ls,nilV,goodAtom,T.ok]')
  if d.startswith('setSlot'):p('  apply IsObj.slotSet\n  case hv => simp [present,'+{47:'no,flag',49:'num',55:'text,units'}[i]+',T.ok]')
  if 'nativeFn' in d:p('  apply nativeOK\n  · apply preOk; decide +kernel')
  p('  apply builtinOK\n  · simp [text,units,T.ok]\n  · decide +kernel')
 tags=re.findall(r'pair \(pre ("[^"]+")\) shadow(\d+)',o)
 assert len(tags)==74
 p('theorem initial_ok : initial.ok = true := by')
 p('  have hg : (pre "prealloc_global").ok = true := preOk _ (by decide +kernel)')
 p('  have hi : shadowObjects.all T.ok = true := by')
 p('    simp only [shadowObjects,shadowObjects0,shadowObjects26,shadowObjects52,List.all_append,List.all_cons,List.all_nil,Bool.and_eq_true, and_true]')
 p('    repeat\' apply And.intro')
 for k,i in tags:
  p(f'    · simp only [pair,T.ok,List.all_cons,List.all_nil,preOk {k} (by decide +kernel),object_{i}.clean,Bool.and_true]')
 p('  have he : initialObjects = shadowObjects := by rfl')
 p('  simp only [initial,he,ls,T.ok,List.all_cons,List.all_nil,hi,pair,globalEnv,envObj,hg,no,flag,Bool.and_true]')
 p(end)
