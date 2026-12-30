import Test262StringReplaceStaticsText

/-! Composition of the successful seed, the snapshot, a functional
String replacement, any further primitive template replacements and
the final ordered comparison. No observation can force a particular
spelling of either legacy capture. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceStatics
open Objects
open Values (Text Number)
open Strings (allowed allowed_iff)
open RegExpLegacySnapshot (saved Preserved preserved)
open RegExpLegacyAccess (Convert World)
open Strings.Functional (Job)
open Strings.Replacement (positions)

structure Program where
  seed : Seed
  action : Action
  rest : List Substitution
  deriving Repr, Lean.ToExpr

def check (p : Program) : Bool :=
  fired p.seed && (p.action.check && p.rest.all (fun x => (run p.action x).isSome))

structure Verified (p : Program) : Prop where
  exec : Fired p.seed
  ordinary : StringReplace.Listed .once ∧ hidden p.action.needle
  callback : ∀ v, Replaced p.action v
  strings : AppliedAll p.action p.rest
  stable : ∀ cast v, Preserved cast v

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨found,steps⟩ := Bool.and_eq_true_iff.mp later
  exact ⟨executed first,builtin _,replaced found,appliedAll steps,preserved⟩

end JsProof.Test262.StringReplaceStatics
