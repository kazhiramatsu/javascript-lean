import FlowTemporalOptionsAccess

/-!
A caught exception must come from the first invalid field in the actual
sequence of option reads. Appending more option-processing steps after
that error cannot change the failing operation or the log.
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

open TemporalInvalidComposition (catchRange catch_iff)

theorem scan_append {more : List Options.Step}
    (ran : Trace (scan a k lookup order) w (err,keys) t) :
    Trace (scan a k lookup (order ++ more)) w (err,keys) t := by
  obtain ⟨ok,rfl⟩ := scan_sound (trace_iff.mp ran)
  refine trace_iff.mpr (scan_complete ?_)
  clear ran
  induction ok with
  | error got bad => exact .error got bad
  | next got yes _ ih => exact .next got yes ih

def reject (r : TemporalInvalid.Realm) (p : TemporalOptions.Program) (x : Text)
    (a : ObjectId) : Code S Unit :=
  (scan a p.kind (p.request.lookup x) p.order).bind fun failure =>
    seq (ensure (decide (failure.1.field = p.request.key))) (catchRange r)

theorem reject_iff : Runs sys (reject r p x a) w () t ↔
    ∃ err : Options.Step, err.field = p.request.key ∧
      ReadTo w a p.kind (p.request.lookup x) p.order err
        (Options.untilError p.kind (p.request.lookup x) p.order) ∧
      TemporalInvalid.Caught r w t := by
  rw [reject,Runs.bind_iff]
  constructor
  · rintro ⟨⟨step,log⟩,_,ran,tail⟩
    obtain ⟨observed,rfl⟩ := scan_sound ran
    obtain ⟨key,caught⟩ := test_step.mp tail
    have eq := observed.valid.2
    rw [eq] at observed
    exact ⟨step,of_decide_eq_true key,observed,catch_iff.mp caught⟩
  · rintro ⟨_,key,observed,caught⟩
    exact ⟨_,_,scan_complete observed,test_step.mpr ⟨decide_eq_true key,catch_iff.mpr caught⟩⟩

theorem error_site (h : Trace (reject r p x a) w () t) :
    ∃ err : Options.Step, Options.errorAt p.kind (p.request.lookup x) p.order = some err ∧
      p.request.lookup x err.field = some x ∧ err.check p.kind (p.request.lookup x) = .outOfRange ∧
      t = w.push (TemporalInvalid.rangeObject r) none := by
  obtain ⟨_,key,observed,_,eq,_⟩ := reject_iff.mp (trace_iff.mp h)
  obtain ⟨whereAt,what,how⟩ := actual_string observed key
  unfold TemporalInvalid.raiseRange at eq
  cases eq
  exact ⟨_,whereAt,what,how,rfl⟩

end JsProof.Test262.TemporalOptionsComposition
