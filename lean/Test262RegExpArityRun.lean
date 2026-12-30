import Test262RegExpArityLookup

/-! Every statement uses the preceding allocation state. All
observable paths end at the same intrinsic own length descriptor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpArity
open Objects
open TypedArrayBrands (Tokens Reader)
open RegExpModifier (Source)
open RegExpFlagViews (create Created created native)
open RegExpIterator (globalId)
open StringMatchIterator (ctor)
open StringFlags (prototype)
open StringScripts (World State)
open PrimitiveHome (key)

structure Statement where
  receiver : Option Source
  expected : Nat
  deriving Lean.ToExpr

abbrev Program := List Statement

def run : StringFlags.Realm → Program → Option StringFlags.Realm
  | r,[] => some r
  | r,s :: ss =>
    if s.expected = arity then
      match s.receiver with
      | none => run r ss
      | some x => do
        let (_,u) ← create r x
        run u ss
    else none

inductive Obtained (r : StringFlags.Realm) : Option Source → StringFlags.Realm → Prop
  | global : IntrinsicOwn.Reads r.heap globalId (key "RegExp") (.object ctor) →
    Obtained r none r
  | receiver : Created r x i u → (∀ call, Get call u.heap i (key "constructor")
      (.object i) 2 (.normal (.object ctor),u.heap)) → Obtained r (some x) u

inductive Ran : StringFlags.Realm → Program → StringFlags.Realm → Prop
  | done : Standard r.heap → Ran r [] r
  | next : Obtained r s.receiver u →
    IntrinsicOwn.Reads u.heap ctor Assign.lengthKey (n s.expected) →
    Ran u ss t → Ran r (s :: ss) t

theorem ran (ok : Standard r.heap) (hit : run r p = some t) : Ran r p t := by
  induction p generalizing r with
  | nil => cases hit;exact .done ok
  | cons s ss ih =>
    rw [run] at hit
    split at hit
    next same =>
      cases arg : s.receiver with
      | none =>
        rw [arg] at hit
        refine .next (u := r) ?_ ?_ (ih ok hit)
        · rw [arg];exact .global (global_read ok)
        · rw [same];exact length_read ok
      | some x =>
        rw [arg] at hit
        obtain ⟨⟨i,u⟩,made,tail⟩ := Assign.bind_some_iff.mp hit
        have step := created made
        have kept := preserved ok step
        refine .next (u := u) ?_ ?_ (ih kept tail)
        · rw [arg];exact .receiver step (inherited ok step)
        · rw [same];exact length_read kept
    next => cases hit

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) :=
  JsProof.Test262.Properties.intrinsicArity "RegExp" = some arity ∧ ∃ t, Ran initial p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases eq : run initial p with
  | none => rw [eq] at ok;cases ok
  | some t => exact ⟨signature.1,t,ran standard eq⟩

end JsProof.Test262.RegExpArity
