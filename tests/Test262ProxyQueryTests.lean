import Test262Reflexivity
import Test262ProxyQuery

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ProxyQuery.Checks
open Objects Values




open GeneratorMeta (ascii key num flag)
open Assign (indexKey lengthKey)
open Objects.Proxies

def symbolCase : Section :=
  ⟨.blank,.null "get",[.read .direct privateKey (.actual (num 40)),
    .read .child (indexKey 10) (.actual (num 88)),.read .direct (key "bar") (.actual .undef)],
   true,some (.switchKey [(privateKey,num 40),(key "10",num 88)])⟩

def hasCase : Section :=
  ⟨.blank,.undefined "get",[.has .child privateKey true,.has .direct (indexKey 10) true,
    .has .direct (indexKey 1) false],true,some (.includes [privateKey,key "10"])⟩

def receiver : Section :=
  ⟨.receiver,.null "get",[.read .direct (key "attr") .self,.read .sibling (key "attr") .self],
    false,none⟩

def boxed : Section :=
  ⟨.string [55357,56832],.absent,[.has .direct (indexKey 1) true,.has .direct (indexKey 2) false,
    .read .direct lengthKey (.actual (num 2)),
    .read .child (indexKey 1) (.actual (.primitive (.text [56832])))],true,none⟩

example : verify false [symbolCase,hasCase,receiver,boxed] = true := by kernel_rfl
example : verify false [{receiver with queries :=
  [.read .sibling (key "attr") (.actual (.object ProxyForward.targetId))]}] = false := by kernel_rfl
example : verify false [{symbolCase with trap := some (.switchKey [(key "sym",num 40)])}] =
    false := by kernel_rfl
example : verify true [⟨.array [4,3],.undefined "get",[.array],true,none⟩] =
    true := by kernel_rfl
example : verify false [⟨.array [4,3],.undefined "get",[.array],true,none⟩] =
    false := by kernel_rfl

def observed (s : String) := match lexAll s with
  | .ok t => (parse t).any (verify false)
  | _ => false

def typed (arm : String) :=
  "var stringTarget=new Proxy(new String('abcd'),{});var stringProxy=" ++
  "new Proxy(stringTarget,{});assert.sameValue(stringProxy.length,4);" ++
  "var sym=Symbol();var target=new Proxy({}, {get:function(_target,key){" ++
  "switch(key){case " ++ arm ++ ":return 68;}}});var proxy=new Proxy(target,{});" ++
  "assert.sameValue(proxy[10],68);"
example : observed (typed "'10'") = true := by kernel_rfl
example : observed (typed "10") = false := by kernel_rfl
example : observed ("var regExp=/(?:)/m;var regExpTarget=new Proxy(regExp,{});" ++
    "var regExpProxy=new Proxy(regExpTarget,{});assert(Symbol.replace in regExpProxy);" ++
    "var functionTarget=new Proxy(function(_arg){},{});var functionProxy=" ++
    "new Proxy(functionTarget,{});assert(Reflect.has(functionProxy,'length'));") =
    true := by kernel_rfl

#print axioms JsProof.Objects.Proxies.Forward.selected_has
#print axioms JsProof.Objects.Proxies.Forward.selected_get
#print axioms JsProof.Test262.ProxyQuery.passBoth

end JsProof.Test262.ProxyQuery.Checks
