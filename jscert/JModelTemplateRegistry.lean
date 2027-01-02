import JModelImmutableMachine
import Test262TemplateValuesMap

/-!
GetTemplateObject in a private state. A miss appends the cooked and
raw arrays in sequence before installing the cache entry. A hit verifies
both the supplied prototype and parts and returns without allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateRegistry
open Test262 Test262.TemplateValues
open Template (Parts Site Live)
open Objects (ObjectId)
open Flow.Linear (Code effect fetch)
open AsyncMachine (Ends)

abbrev World := Template.State

def allocate (k : Site) (p : ObjectId) (xs : Parts) : Code World ObjectId :=
  .read fun w =>
    let (i,t) := w.heap.allocate (Template.cooked p xs (w.heap.nodes.length + 1))
    .write {w with heap := t} (.read fun u =>
      let raw := (u.heap.allocate (Template.raw p xs)).2
      .write {u with heap := raw} (.read fun v =>
        .write {v with cache := ⟨k,p,xs,i⟩::v.cache} (.done i)))

theorem created (w : World) (k : Site) (p : ObjectId) (xs : Parts) :
    effect (allocate k p xs) w = some (w.create k p xs) := rfl

def issue (k : Site) (p : ObjectId) (xs : Parts) : Code World ObjectId :=
  .read fun w => fetch (guard (xs ≠ [] ∧ xs.length ≤ Objects.Arrays.maxLength)) fun _ =>
    match Template.find k w.cache with
    | some e => fetch (guard (e.proto = p ∧ e.parts = xs)) fun _ => .done e.pointer
    | none => allocate k p xs

theorem effect_eq (w : World) (k : Site) (p : ObjectId) (xs : Parts) :
    effect (issue k p xs) w = Template.request w k p xs := by
  rw [issue,effect,Flow.Linear.lookup,Template.request]
  cases (guard (xs ≠ [] ∧ xs.length ≤ Objects.Arrays.maxLength) : Option Unit) with
  | none => rfl
  | some _ =>
    dsimp only [Bind.bind,Option.bind]
    cases Template.find k w.cache with
    | none => exact created w k p xs
    | some e =>
      dsimp only
      rw [Flow.Linear.lookup]
      rfl

variable {w t : World} {k : Site} {p i : ObjectId} {xs : Parts}

theorem issued (ready : w.Valid) :
    Ends (issue k p xs) w i t ↔ Template.Request w k p xs i t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,effect_eq,Template.request_iff ready]

theorem retained (ready : w.Valid) (ran : Ends (issue k p xs) w i t) :
    t.Valid ∧ Live t.heap p i xs ∧ Ends (issue k p xs) t i t ∧
    ∀ j o, w.heap.node j = some o → t.heap.node j = some o := by
  have step := (issued ready).mp ran
  refine ⟨step.valid ready,step.live ready,?_,fun _ _ h => step.preserves h⟩
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,effect_eq]
  exact step.repeat ready

theorem registry (ready : w.Valid) (ran : Ends (issue k p xs) w i t) :
    Template.find k t.cache = some ⟨k,p,xs,i⟩ ∧
    ∀ j, j ≠ k → Template.find j t.cache = Template.find j w.cache := by
  have step := (issued ready).mp ran
  exact ⟨step.recorded,fun _ other => step.others other⟩

end JsProof.JSCert.Registered.TemplateRegistry
