import Test262Reflexivity
import Test262ProxyForward

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ProxyForward.Checks
open Objects Values




open GeneratorMeta (num)
open Objects.Proxies

def check (s : String) : Bool :=
  match lexAll s with
  | .ok t => (parse t).any verify
  | _ => false

def source (inc line : String) : String :=
  "var calls=0; var _context; var target=new Proxy(function(){}, { apply: " ++
  "function(_target,context,args){calls" ++ inc ++ ";_context=context;return args[0]+args[1];},})" ++
  line ++ "var p=new Proxy(target,{apply:null});var context={};var res=p.call(context,21,23);" ++
  "assert.sameValue(calls,1);assert.sameValue(_context,context);assert.sameValue(res,44);"

example : check (source "++" "\n") = true := by kernel_rfl
example : check (source "++" " ") = false := by kernel_rfl
example : check (source "\n++" ";") = false := by kernel_rfl
example : check (source "++" "\n" ++ "target();") = false := by kernel_rfl
example : check ("var P=new Proxy(function(){throw new Test262Error('oops');}," ++
    "{construct:function(t,c,args){return {sum:789};}});" ++
    "assert.sameValue((new P(4,5)).sum,789);") = true := by kernel_rfl

def testCase : Program :=
  ⟨.total true (.undefined "construct") 17 18,num 35,some 1,some (.object otherId)⟩
example : verify testCase = true := by kernel_rfl
example : verify {testCase with count := some 2} = false := by kernel_rfl
example : verify {testCase with saved := some (.object outerId)} = false := by kernel_rfl
example : verify {testCase with expected := num 34} = false := by kernel_rfl
example : verify ⟨.saved,.object resultId,none,none⟩ = true := by kernel_rfl
example : verify ⟨.saved,.object targetId,none,none⟩ = false := by kernel_rfl

def state := initial (0 : Nat) plain .absent .absent
def changing : Forward.Lookup Nat := fun h _ => some (.normal none,{h with extra := h.extra+1})
def revokedAtTwo : Forward.Links Nat := fun h i =>
  if h.extra = 2 then .revoked else links h i

example : Forward.route revokedAtTwo changing 3 state outerId =
    some (.typeError,{state with extra := 2}) := by kernel_rfl
example : Forward.route revokedAtTwo changing 2 state outerId = none := by kernel_rfl
example : Forward.route links changing 3 state outerId =
    some (.normal (.ordinary targetId),{state with extra := 2}) := by kernel_rfl

#print axioms JsProof.Objects.Proxies.Forward.compatible
#print axioms JsProof.Objects.Proxies.Forward.Reaches.unique
#print axioms JsProof.Objects.Proxies.Forward.primitive_after_call
#print axioms JsProof.Objects.Proxies.Forward.route_iff
#print axioms JsProof.Objects.Proxies.Forward.absent
#print axioms JsProof.Objects.Proxies.Forward.selected
#print axioms JsProof.Objects.Proxies.Forward.lookup_exception
#print axioms JsProof.Objects.Proxies.Forward.forward_apply
#print axioms JsProof.Objects.Proxies.Forward.forward_construct
#print axioms JsProof.Objects.Proxies.Forward.selected_apply
#print axioms JsProof.Objects.Proxies.Forward.selected_construct
#print axioms JsProof.Objects.Proxies.Forward.reflectApply
#print axioms JsProof.Objects.Proxies.Forward.reflectConstruct
#print axioms JsProof.Test262.ProxyForward.passBoth
end JsProof.Test262.ProxyForward.Checks
