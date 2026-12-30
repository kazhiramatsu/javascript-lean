import Test262TemporalStringPrecision
import ObjectTemporalResolutionUnit

/-!
Compute the formatted value without using the expected text. The existing printer verifier also checks the inverse ISO parse for non-duration results. Unit spelling changes neither the options record nor the result for any temporal payload.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayPlural
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open Resolution (singular plural names)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}

def str (x : Text) : V := .primitive (.text x)

def option (x : Text) : Bag := .literal [(.smallestUnit,str x)]

def query (name : String) (x s : Text) : Query := ⟨name,option x,s⟩

def output (cfg : Setting) (v : Payload) : Option Text := do
  match v with
  | .duration d => displayDuration cfg.precision cfg.mode d
  | _ =>
    let rounded ← Rounding.compute cfg.mode cfg.precision.measure 0 v
    Render.encode cfg.precision rounded

def compute (v : Payload) (x : Text) : Option Text := do
  let cfg ← settings v.family (option x)
  let spelling ← output cfg v
  guard (printValue cfg v spelling)
  return spelling

theorem answer (name : String) (ok : compute v x = some s) :
    Query.test v (query name x s) = true := by
  unfold compute at ok
  obtain ⟨cfg,found,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨val,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  unfold guard at hit
  split at hit
  · change true && (settings v.family (option x)).any (fun c => printValue c v s) = true
    rw [found]
    exact (by assumption : printValue cfg v s = true)
  · cases hit

theorem spelling (f : Family) (u : Measure) :
    settings f (option (plural u)) = settings f (option (singular u)) := by
  cases f <;> cases u <;> rfl

theorem equivalent (v : Payload) (u : Measure) :
    compute v (plural u) = compute v (singular u) := by
  unfold compute
  rw [spelling]

end JsProof.Test262.TemporalDisplayPlural
