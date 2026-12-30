import Test262RegExpFactoryRenderingObserve

/-! Two witnessed executions share the entire setup. An unequal source
assertion ends the grouped execution before any flag assertions. -/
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
open RegExpRecompile (Machine)
open RegExpContext (Literal)

inductive Exit where
  | normal
  | failedSource (actual expected : Text)

inductive Executed (p : Program) (i : ObjectId) (m : Machine) (r : Render) : Exit → Prop where
  | normal : Before p i m → r p.arg.original = p.wanted →
    After p i m → Executed p i m r .normal
  | failed : Before p i m → r p.arg.original ≠ p.wanted →
    Executed p i m r (.failedSource (r p.arg.original) p.wanted)

def check (p : Program) :=
  match prepare p.arg with
  | none => false
  | some (i,m) => front p i m &&
    (decide (compact p.arg.original = p.wanted) && after p i m)

def Verified (p : Program) :=
  ∃ i m q, Prepared p.arg i m ∧ m.slots i = some (slot p.arg q) ∧
    Pair p.arg.original q ∧
    Executed p i m compact .normal ∧
    Executed p i m grouped (.failedSource (grouped p.arg.original) p.wanted)

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases run : prepare p.arg with
  | none => rw [run] at ok;cases ok
  | some pair =>
    obtain ⟨i,m⟩ := pair
    rw [run] at ok
    obtain ⟨frontOk,others⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨equal,flags⟩ := Bool.and_eq_true_iff.mp others
    have pre := prepared run
    have read := observed pre frontOk
    have goal := of_decide_eq_true equal
    obtain ⟨h,q,_,built,_,_,slotEq⟩ := prepared run
    exact ⟨i,m,q,pre,slotEq,built.renders,.normal read goal (observedFlags flags),
      .failed read fun eq => built.renders.distinct (goal.trans eq.symm)⟩

end JsProof.Test262.RegExpFactoryRendering
