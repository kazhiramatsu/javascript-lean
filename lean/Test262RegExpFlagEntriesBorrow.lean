import Test262RegExpFlagViews

/-! Borrowed individual flag getters inspect only the receiver's
internal slot. A Proxy never consults its get trap in this path.
The descriptor object and the callable getter keep distinct identities. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagEntries
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpFlags (Flag)
open RegExpInventory (Target extract Extracted extracted)
open StringFlags (prototype reading)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype callId)
open PrimitiveHome (key)
open RegExpFlagViews (create Created created initial native argument Arg build proxyName callVia
  typeError fresh)
open RegExpModifier (Source)

def foreign (s : StringFlags.Scope) : Objects.Value → Bool
  | .object i => decide (i ≠ prototype ∧ StringFlags.original s i = none)
  | _ => true

theorem rejected (ok : foreign s v = true) (h : World) (f : Flag) :
    StringFlags.getter s (reading f) v [] h = (.typeError,h) := by
  rw [StringFlags.getter,StringFlags.found]
  change (RegExpFlags.has prototype (StringFlags.original s) f v,h) = _
  cases v with
  | primitive | symbol => rfl
  | object i =>
    rw [foreign] at ok
    obtain ⟨a,b⟩ := of_decide_eq_true ok
    rw [RegExpFlags.has_other b a]

def borrow : World → List Flag → Option World
  | h,[] => some h
  | h,f :: fs => do
    if typeError.check h then
      let (_,t) ← extract h (.field f)
      if (callVia (.field f)).check t then borrow t fs else none
    else none

inductive Threw (s : StringFlags.Scope) (v : Objects.Value) : World → List Flag → World → Prop
  | done : Threw s v h [] h
  | next : typeError.Read h → Extracted h (.field f) j t → (callVia (.field f)).Read t →
    StringFlags.getter s (reading f) v [] t = (.typeError,t) →
    Threw s v t fs u → Threw s v h (f :: fs) u

theorem threw (brand : foreign s v = true) (ok : borrow h fs = some t) : Threw s v h fs t := by
  induction fs generalizing h with
  | nil => cases ok;exact .done
  | cons f fs ih =>
    rw [borrow] at ok
    split at ok
    next path =>
      obtain ⟨⟨j,u⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
      dsimp only at ok
      split at ok
      next method =>
        exact .next (Lookup.read path) (extracted made) (Lookup.read method)
          (rejected brand u f) (ih ok)
      next => cases ok
    next => cases ok

def prepare (h : World) (a : Arg) :=
  match a with
  | .proxy _ => proxyName.check h
  | _ => true

def failAll (r : StringFlags.Realm) (fs : List Flag) (a : Arg) : Option World :=
  let p := build r.heap a
  if prepare r.heap a && foreign r.scope p.self then borrow p.heap fs else none

def Failed (r : StringFlags.Realm) (fs : List Flag) (a : Arg) (u : World) :=
  let p := build r.heap a
  (∀ b, a = .proxy b → proxyName.Read r.heap) ∧ foreign r.scope p.self = true ∧
    Threw r.scope p.self p.heap fs u

theorem failed (ok : failAll r fs a = some t) : Failed r fs a t := by
  dsimp only [failAll,Failed] at *
  split at ok
  next guarded =>
    obtain ⟨path,brand⟩ := Bool.and_eq_true_iff.mp guarded
    refine ⟨?_,brand,threw brand ok⟩
    intro b eq
    subst a
    exact Lookup.read path
  next => cases ok

end JsProof.Test262.RegExpFlagEntries
