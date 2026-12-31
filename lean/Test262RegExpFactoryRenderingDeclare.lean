import Test262RegExpFactoryRenderingInit

/-! Script declaration instantiation creates all var bindings
before evaluating the first initializer. A saved string is read
at argument evaluation and again by the later assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpFactoryRendering
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpDisplay (Render Original)
open RegExpReplacementRendering (compact grouped install validPair paired Pair)
open RegExpConstructor (raw ready protoKey sourceKey Converted Initialized)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open RegExpMatch (Lookup)
open Assign (bind_some_iff)
open RegExpContext (Literal)
open RegExpRecompile (Machine Parsed)

def savedRef (s : Text) : Lookup := ⟨globalId,localKey,text s⟩

def declare (a : Argument) : Option World := do
  match a with
  | .saved s f =>
    let h ← GlobalVar.introduce globalId root localKey
    let t ← GlobalVar.introduce globalId h (Argument.saved s f).result
    let v ← GlobalVar.place globalId t localKey (text s)
    if (savedRef s).check v then some v else none
  | _ => GlobalVar.introduce globalId root a.result

inductive Declared (strict : Bool) : Argument → World → Prop where
  | saved : GlobalVar.Introduced globalId strict root localKey h →
    GlobalVar.Introduced globalId strict h (Argument.saved s f).result t →
    GlobalVar.Placed globalId getter strict t localKey (text s) v →
    (savedRef s).Read v → Declared strict (.saved s f) v
  | single : a.expectedRef = false →
    GlobalVar.Introduced globalId strict root a.result h → Declared strict a h

theorem declared (ok : declare a = some v) (strict : Bool) : Declared strict a v := by
  cases a with
  | saved s f =>
    unfold declare at ok
    obtain ⟨h,pre,rest⟩ := bind_some_iff.mp ok
    obtain ⟨t,sec,put⟩ := bind_some_iff.mp rest
    obtain ⟨w,value,last⟩ := bind_some_iff.mp put
    split at last
    next good =>
      cases last
      exact .saved (GlobalVar.introduced pre strict) (GlobalVar.introduced sec strict)
        (GlobalVar.placed getter value strict) (Lookup.read good)
    next => cases last
  | converter | nullish => exact .single rfl (GlobalVar.introduced ok strict)

def slot (a : Argument) (p : Literal) : Parsed := ⟨a.pattern,a.flags,.units p.rule⟩

def store (t : World) (a : Argument) (i : ObjectId) (p : Literal) : Machine :=
  ⟨t,fun j => if j = i then some (slot a p) else none⟩

def prepare (a : Argument) : Option (ObjectId × Machine) := do
  let h ← declare a
  let p ← create h a
  let i := resultId h a
  let t ← GlobalVar.place globalId (finalHeap h a) a.result (.object i)
  return (i,store t a i p)

def Prepared (a : Argument) (i : ObjectId) (m : Machine) : Prop :=
  ∃ h p, (∀ strict, Declared strict a h) ∧ Created h a p ∧
    i = resultId h a ∧ (∀ strict, GlobalVar.Placed globalId getter strict (finalHeap h a)
      a.result (.object i) m.heap) ∧ m.slots i = some (slot a p)

theorem prepared (ok : prepare a = some (i,m)) : Prepared a i m := by
  unfold prepare at ok
  obtain ⟨h,pre,rest⟩ := bind_some_iff.mp ok
  obtain ⟨p,built,put⟩ := bind_some_iff.mp rest
  obtain ⟨t,placed,last⟩ := bind_some_iff.mp put
  cases last
  exact ⟨h,p,declared pre,created built,rfl,GlobalVar.placed getter placed,
    ite_eq_left rfl⟩

end JsProof.Test262.RegExpFactoryRendering
