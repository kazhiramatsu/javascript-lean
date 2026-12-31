import Test262FunctionNativeSpellingsConvert

/-! Only the first bound function changes between witnesses.
The implementation-defined choice is thus consistent per function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNativeSpellings
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open JsProof.Test262.AsyncNative (Receiver Obj stringify)

open AsyncRendering (Parameters)
abbrev Choice := Target → Bool

def candidate (t : Target) (opts : Choice) (changed : Bool) :=
  let params : Parameters := if changed && decide (t = .anonymous) then .template else .empty
  display t (opts t) params

def Valid (opts : Choice) (t : Target) (s : Text) :=
  Resolved t ∧ (t.subject (opts t)).callable = true ∧
    stringify (t.subject (opts t)) = .native (t.initial (opts t)) ∧
    Permitted (t.initial (opts t)) s

theorem valid (opts : Choice) (t : Target) (changed : Bool) :
    Valid opts t (candidate t opts changed) :=
  ⟨resolved t,(classified _ _).1,(classified _ _).2,admissible t _ _⟩

theorem ordinary_matched (a : Bool) (t : Target) :
    HarnessNative.Matched (display t a .empty) := by
  apply HarnessNative.check_iff.mp
  cases t <;> cases a <;> rfl

theorem initializer_missed (a : Bool) :
    ¬ HarnessNative.Matched (display .anonymous a .template) := by
  intro matched
  have bad := HarnessNative.accepts_iff.mpr matched
  cases a <;> cases bad

inductive Outcome where
  | passed (n : Nat)
  | failed (index : Nat)

inductive Observed (opts : Choice) : List Target → List Text → Nat → Outcome → Prop where
  | done : Observed opts [] [] n (.passed n)
  | pass : Valid opts t s → Appended s → HarnessNative.Matched s →
      Observed opts ts ss (n+1) result → Observed opts (t::ts) (s::ss) n result
  | fail : Valid opts t s → Appended s → ¬ HarnessNative.Matched s →
      Observed opts (t::ts) [s] n (.failed n)

theorem all_matched (opts : Choice) (ts : List Target) (n : Nat) :
    Observed opts ts (ts.map (fun t => candidate t opts false)) n (.passed (n + ts.length)) := by
  induction ts generalizing n with
  | nil => exact .done
  | cons t ts ih =>
    have step := ih (n+1)
    rw [Nat.add_right_comm] at step
    exact .pass (valid opts t false) (appended _) (ordinary_matched _ _) step

theorem both (opts : Choice) :
    Observed opts targets (targets.map (fun t => candidate t opts false)) 0 (.passed 11) ∧
    Observed opts targets [candidate .anonymous opts true] 0 (.failed 0) :=
  ⟨all_matched opts targets 0,
    .fail (valid opts _ true) (appended _) (initializer_missed _)⟩

end JsProof.Test262.FunctionNativeSpellings
