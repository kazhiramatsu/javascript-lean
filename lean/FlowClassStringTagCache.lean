import FlowClassLinearScope
import Test262TemplateValuesMap

/-! Template registry requests are keyed by realm, compilation and parse offset. On a miss both arrays are allocated before registering the key. A hit must agree on both prototype and parts. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TemplateValues.TemplateFlow
open Objects
open Flow (Runs)
open Flow.Linear (Code effect sequence machine fetch insist emit)
open Template (State Site Parts Request)

def create (k : Site) (p : ObjectId) (xs : Parts) : Code State ObjectId :=
  .read fun w =>
    let (i,t) := w.heap.allocate (Template.cooked p xs (w.heap.nodes.length+1))
    .write {w with heap := t} <|
    .read fun u =>
      let a := (u.heap.allocate (Template.raw p xs)).2
      .write {u with heap := a} <|
      .read fun v => .write {v with cache := ⟨k,p,xs,i⟩::v.cache} (.done i)

theorem create_effect (k p xs w) : effect (create k p xs) w = some (w.create k p xs) := rfl

def request (k : Site) (p : ObjectId) (xs : Parts) : Code State ObjectId :=
  insist (decide (xs ≠ [] ∧ xs.length ≤ Arrays.maxLength)) <|
    .read fun w => match Template.find k w.cache with
      | some e => insist (decide (e.proto = p ∧ e.parts = xs)) (.done e.pointer)
      | none => create k p xs

theorem request_effect (k p xs w) : effect (request k p xs) w = Template.request w k p xs := by
  rw [request,Template.request]
  unfold guard
  by_cases room : xs ≠ [] ∧ xs.length ≤ Arrays.maxLength
  · rw [decide_eq_true room,ite_eq_left room]
    rw [insist,ite_eq_left rfl,effect]
    cases Template.find k w.cache with
    | none => rfl
    | some e =>
      dsimp only
      by_cases hit : e.proto = p ∧ e.parts = xs
      · rw [decide_eq_true hit,ite_eq_left hit];rfl
      rw [decide_eq_false hit,ite_eq_right hit];rfl
  rw [decide_eq_false room,ite_eq_right room]
  rfl

theorem request_iff {k p xs} {w : State} {i t} (valid : w.Valid) :
    Runs machine (request k p xs) w i t ↔ Template.Request w k p xs i t := by
  rw [Flow.Linear.runs_iff,request_effect,Template.request_iff valid]

theorem stable {k p xs} {w : State} {i t} (valid : w.Valid)
    (run : Runs machine (request k p xs) w i t) :
    t.Valid ∧ Template.Live t.heap p i xs ∧ Runs machine (request k p xs) t i t := by
  have made := (request_iff valid).mp run
  exact ⟨made.valid valid,made.live valid,Flow.Linear.runs_iff.mpr
    ((request_effect ..).trans (made.repeat valid))⟩

end JsProof.Test262.TemplateValues.TemplateFlow
