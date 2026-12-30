import Test262RegExpSplitIsRegExpClone

/-! Read the global variable in the heap after full split collection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitIsRegExp
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpFlagSwap (descriptor hooks)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)

def callee (x : Site) := RegExpBirth.lookup x.program.receiver x.id :: Kind.split.path x.id
def observation (p : Program) : Lookup := ⟨globalId,key p.flag,bit p.expected⟩

def run (p : Program) : Option World := do
  let (x,h) ← setup p
  if resolve h (callee x) then
    let (_,t) ← RegExpSplitCollect.run (ops x) h x.id p.subject .undef
    if (observation p).check t then some t else none
  else none

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ x h j t, Prepared p x h ∧ Resolved h (callee x) ∧
    Applied x h p.subject j t ∧ (observation p).Read t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : run p with
  | none => rw [hr] at ok;cases ok
  | some t =>
    unfold run at hr
    obtain ⟨⟨x,h⟩,start,hr⟩ := Assign.bind_some_iff.mp hr
    dsimp only at hr
    split at hr
    next bindings =>
      obtain ⟨⟨j,u⟩,ran,hr⟩ := Assign.bind_some_iff.mp hr
      dsimp only at hr
      split at hr
      next read =>
        exact ⟨x,h,j,u,prepared start,resolved bindings,applied ran,Lookup.read read⟩
      next => cases hr
    next => cases hr

end JsProof.Test262.RegExpSplitIsRegExp
