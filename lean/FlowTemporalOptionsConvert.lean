import FlowTemporalOptionsEntry
import FlowTemporalFieldsBag

/-!
Difference methods make a fresh copy of the other operand after entering
the call. Read its internal payload in the current world. This inversion
also applies independently of the source checker and realm setup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptionsComposition
open Objects Objects.Temporal TemporalOptions
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Flow (Runs)
variable {S : Type} {w t u v : World S} {r : TemporalInvalid.Realm} {strict : Bool}
  {p : TemporalOptions.Program} {sys : Machine S} {i j a : ObjectId} {x : Text}
  {k : Options.Kind} {lookup : Options.Lookup} {s err : Options.Step}
  {order : List Options.Step} {keys : List Options.Field}

open TemporalInvalidComposition (prior prior_run prior_preserves)

theorem prior_iff : Runs sys (prior r i false) w () t ↔ TemporalInvalid.BeforeString r w i false t := by
  refine ⟨?_,prior_run⟩
  rw [prior,Runs.read_iff]
  cases hit : w.internal i with
  | none => intro bad; cases bad
  | some value =>
    intro run
    obtain ⟨j,_,alloc,done⟩ := Runs.bind_iff.mp run
    cases done
    have made := Runs.action_iff.mp alloc
    have plan : Runs sys (TemporalFields.create r.prototype value) w j t :=
      Runs.action_iff.mpr made
    exact .second hit made (TemporalFields.create_iff.mp plan).2

def convert (r : TemporalInvalid.Realm) (p : TemporalOptions.Program) (i j : ObjectId) :
    Code S Unit :=
  if p.kind = .difference then prior r (p.other i j) false else .done ()

theorem convert_iff : Runs sys (convert r p i j) w () t ↔ Convert r w p i j t := by
  rw [convert,Convert]
  by_cases diff : p.kind = .difference
  · rw [ite_eq_left diff,ite_eq_left diff,prior_iff]
  · rw [ite_eq_right diff,ite_eq_right diff]
    exact ⟨(fun h => by cases h; rfl),fun h => by cases h; exact .done⟩

theorem convert_preserves (ok : Convert r w p i j t) : w.extendsHeap t := by
  rw [Convert] at ok
  split at ok
  · exact prior_preserves ok
  · cases ok; exact World.unchanged _

end JsProof.Test262.TemporalOptionsComposition
