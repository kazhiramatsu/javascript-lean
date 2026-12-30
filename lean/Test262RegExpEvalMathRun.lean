import Test262RegExpEvalMathAccess

/-! The argument value comes from eval. No assertion participates in
constructor dispatch or matcher initialization. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpEvalMath
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringFlags (Scope prototype)
open Assignments (ascii)
open RegExpConstructor (Ops ready raw zero sourceKey)

open RegExpEvalInvalid (Argument Executed admitted)

structure Program where
  flags : Argument
  assertions : List Query
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  (p.flags.check && accepts pattern p.flags.result) &&
  (!p.assertions.isEmpty && p.assertions.all (test p.flags.result))

inductive Reads (f : Text) : List Query → Prop
  | empty : Reads f []
  | next : Read f q → Reads f qs → Reads f (q :: qs)

theorem reads {f : Text} {qs : List Query} (ok : qs.all (test f) = true) : Reads f qs := by
  induction qs with
  | nil => exact .empty
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true_iff] at ok
    exact .next (read ok.1) (ih ok.2)

structure Verified (p : Program) : Prop where
  introduced : ∀ strict, GlobalVar.Introduced globalId strict initial (key name) before
  selected : Selected
  evaluated : Executed p.flags
  converted : Tagged
  built : Constructed p.flags.result
  decoded : ∃ q, RegExpModifier.Decoded ⟨pattern,some p.flags.result⟩ q
  bound : ∀ strict, GlobalVar.Placed globalId StringScripts.getter strict attached (key name)
    (.object regexpId) after
  nonempty : p.assertions ≠ []
  observations : Reads p.flags.result p.assertions

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨start,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨arg,accepted⟩ := Bool.and_eq_true_iff.mp start
  obtain ⟨nonempty,all⟩ := Bool.and_eq_true_iff.mp rest
  have done := admitted arg
  have made := created done accepted
  refine ⟨introduced,selected,done,tagged,made.1,made.2.1,stored,?_,reads all⟩
  intro empty
  rw [empty] at nonempty
  cases nonempty

end JsProof.Test262.RegExpEvalMath
