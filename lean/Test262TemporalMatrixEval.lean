import Test262TemporalMatrixRead

/-!
Every row must resolve both references, including rows with no units.
Only declarations and the tests binding occupy the outer lexical scope.
At least one inner iteration is required for an accepted Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

-- Only names and hoisting inspect this placeholder. No date is created
-- for the table. Its initializer is the nested array construction.
def reserved : Statement := .date tableName ⟨{},false⟩
def scope (ds : List Statement) := ds ++ [reserved]

def allowed : Statement → Bool
  | .calendar | .options | .date .. => true
  | _ => false

def ready (p : Program) : Bool :=
  p.declarations.all allowed && TemporalMove.separated (scope p.declarations) &&
  decide (p.entries.length ≤ Arrays.maxLength) &&
  p.entries.any (fun q => !q.units.isEmpty)

def Case.check (c : Context) (v z : DateValue) (x : Case) : Bool :=
  (TemporalDistance.evaluate c v z x.call).isSome

def Row.check (c : Context) (st : Store) (q : Row) : Bool :=
  decide (3 + q.units.length ≤ Arrays.maxLength) &&
  match storedDate st q.first,storedDate st q.second with
  | some a,some b => q.units.all (Case.check c a b)
  | _,_ => false

def verify (c : Context) (p : Program) : Bool :=
  ready p && match TemporalMove.run c {} p.declarations with
  | some st => p.entries.all (Row.check c st)
  | none => false

def candidate (body : String) : Bool := Id.run do
  let some c := TemporalDistance.context body | return false
  let some xs := chunks c body | return false
  let some p := assemble (xs.toList.map Prod.snd) | return false
  return verify c p

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Case} {q : Row}
  {strict : Bool} {p : Program}

theorem row {q : Row} (ok : Row.check c st q) :
    3 + q.units.length ≤ Arrays.maxLength ∧
    ∃ v z, storedDate st q.first = some v ∧ storedDate st q.second = some z ∧
      ∀ x ∈ q.units, ∃ d, TemporalDistance.evaluate c v z x.call = some d := by
  obtain ⟨size,good⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true size,?_⟩
  split at good
  · next v z h g =>
    refine ⟨v,z,h,g,?_⟩
    intro x mem
    have run := TemporalBoundary.each good x mem
    unfold Case.check at run
    cases eq : TemporalDistance.evaluate c v z x.call with
    | none => rw [eq] at run;contradiction
    | some d => exact ⟨d,rfl⟩
  · contradiction

end JsProof.Test262.TemporalMatrix
