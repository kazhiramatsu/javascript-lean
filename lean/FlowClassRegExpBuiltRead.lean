import FlowClassRegExpBuiltSlots
import FlowClassRegExpDisplay

/-! Each assertion obtains the property through ordinary Get, checks
    its link to the original slots and observes the actual primitive.
    A direct lastIndex assertion uses SameValue, including signed zero. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpBuilt.BuiltFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open RegExpDisplay (Render)
open Values (Datum)
open RegExpObservation (Field)
open RegExpCoercion (Invocation)
open RegExpCoercion.CoerceFlow (construct construct_iff)
open StringScripts (World)
open StringScripts.StringFlow (Code V)

open RegExpObservation.FieldFlow (obtainField reading_iff stable)

def observeValue (b : Built) (q : Probe) (render : Render) :
    Objects.Completion V → Code Unit
  | .normal (.primitive d) =>
    (expectTrue (decide (d = value b render q.field))).bind fun _ =>
      expectTrue (decide (Harness.same (StringCalls.observe q.typeOnly d) q.expected = q.same))
  | _ => .blocked "expected a primitive native property"

theorem same_iff {d x : Datum} {flag : Bool} :
    decide (Harness.same d x = flag) = true ↔ (d = x ↔ flag = true) := by
  rw [decide_eq_true_eq,← Harness.same_iff]
  cases flag <;> cases Harness.same d x <;> decide

def statement (b : Built) (q : Probe) (render : Render) : Code Unit :=
  (obtainField b.realm b.slots render b.id q.field).bind (observeValue b q render)

theorem representation (b q r) :
    Field.value r b.code q = .primitive (value b r q) := by cases q <;> rfl

def Saw (b : Built) (q : Probe) (render : Render) :=
  RegExpObservation.Read b.realm b.id b.code q.field b.slots render ∧
    q.field.value render b.code = .primitive (value b render q.field) ∧
    (observed b q render = q.expected ↔ q.same = true)

theorem statement_iff {b q render t} :
    Runs machine (statement b q render) b.heap () t ↔ Saw b q render ∧ t = b.heap := by
  rw [statement,Runs.bind_iff]
  constructor
  · rintro ⟨((d|_|_)|_|_),u,read,seen⟩ <;> try cases seen
    obtain ⟨_,_,first,last⟩ := Runs.bind_iff.mp seen
    obtain ⟨hit,firstEq⟩ := (Confirms.test ..).run.mp first
    cases of_decide_eq_true hit
    rw [← representation] at read
    obtain ⟨get,keep⟩ := (reading_iff rfl).mp read
    obtain ⟨tested,eq⟩ := (Confirms.test ..).run.mp last
    exact ⟨⟨get,representation ..,same_iff.mp tested⟩,eq.trans (firstEq.trans keep)⟩
  rintro ⟨⟨get,repr,test⟩,rfl⟩
  have seen := (reading_iff (r := b.realm) rfl).mpr ⟨get,rfl⟩
  rw [repr] at seen
  exact ⟨_,_,seen,.bind ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)
    ((Confirms.test ..).run.mpr ⟨same_iff.mpr test,rfl⟩)⟩

end JsProof.Test262.RegExpBuilt.BuiltFlow
