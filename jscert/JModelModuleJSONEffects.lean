import JModelModuleJSONLoad
import Test262ModuleJSONEffects

/-!
Each assertion returns its truth value and the post-assertion world.
In particular the property helper may change the heap. Read, write and
save observations below are derived from the transition rather than
assumed as additional conditions on clients.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleJSONEffects
open Test262 Test262.ModuleJSON
open Flow (Plan Runs System)

variable {Q R : Type} {sys : System World Q R} {s t : World} {c : ModuleJSON.Scope}
  {a : ModuleJSON.Action} {b : Bool}

def applyOne (c : ModuleJSON.Scope) (a : ModuleJSON.Action) : Plan World Q R Bool :=
  .action (fun s => ModuleJSON.action c s a) "unsupported JSON module action"

theorem apply_iff : Runs sys (applyOne c a) s b t ↔ ModuleJSON.action c s a = some (b,t) :=
  Runs.action_iff

theorem read_pair {x y} (h : Runs sys (applyOne c (.same x y)) s b t) :
    ∃ u v, c.eval s x = some u ∧ c.eval s y = some v ∧ b = same u v ∧
      t = {s with checks := s.checks+1} := by
  have result := apply_iff.mp h
  rw [ModuleJSON.action] at result
  obtain ⟨u,left,result⟩ := Objects.Assign.bind_some_iff.mp result
  obtain ⟨v,right,result⟩ := Objects.Assign.bind_some_iff.mp result
  cases result
  exact ⟨u,v,left,right,rfl,rfl⟩

theorem saved {k x} (h : Runs sys (applyOne c (.save k x)) s true t) :
    ∃ v, c.binding x = some (.data v) ∧
      dataField t.globals (GeneratorMeta.key k) = some v ∧ t.heap = s.heap :=
  published (apply_iff.mp h)

theorem write {x field d} (h : Runs sys (applyOne c (.write x field d)) s b t) :
    b = true ∧ t.globals = s.globals ∧ t.checks = s.checks ∧
    ∃ i, c.object s ⟨x,[]⟩ = some i ∧
      Objects.Set noCalls s.heap i (GeneratorMeta.key field) (.primitive d) (.object i) 3
        (.normal true,t.heap) := by
  have result := apply_iff.mp h
  rw [ModuleJSON.action] at result
  obtain ⟨i,receiver,result⟩ := Objects.Assign.bind_some_iff.mp result
  obtain ⟨heap,update,result⟩ := Objects.Assign.bind_some_iff.mp result
  cases result
  exact ⟨rfl,rfl,rfl,i,receiver,installed update⟩

theorem helper {p name exp} (h : Runs sys (applyOne c (.verify p (.string name) exp)) s true t)
    (calls : Objects.Calls Unit) :
    ∃ i, c.object s p = some i ∧ t.checks = s.checks+1 ∧ t.globals = s.globals ∧
      exp.writable = true ∧ exp.enumerable = true ∧ exp.configurable = true ∧
      ∃ v sample, Harness.same exp.value v = true ∧ trial v = some sample ∧
        CopyScripts.Probed calls s.heap i (.string name) (.primitive v) sample t.heap ∧
        (∀ j, j ≠ i → t.heap.node j = s.heap.node j) := by
  have result := apply_iff.mp h
  rw [ModuleJSON.action] at result
  obtain ⟨i,receiver,result⟩ := Objects.Assign.bind_some_iff.mp result
  obtain ⟨⟨ok,heap⟩,probe,result⟩ := Objects.Assign.bind_some_iff.mp result
  cases result
  exact ⟨i,receiver,rfl,rfl,destructive probe calls⟩

end JsProof.JSCert.Registered.ModuleJSONEffects
