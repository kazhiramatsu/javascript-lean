import FlowLinearStoreMap
import FlowClassicForFinish

/-!
Two representations of the same loop may differ in their initialization
state. Phase-by-phase store maps preserve every finite prefix, including
the completion carried across a continue, a throw, or a labeled break.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
variable {S T A : Type}


structure Simulation (initial current : S → T) (a : Actions S) (b : Actions T) : Prop where
  init : StoreMap initial current a.init b.init
  copy : StoreMap current current a.copy b.copy
  test : StoreMap current current a.test b.test
  body : StoreMap current current a.body b.body
  increment : StoreMap current current a.increment b.increment

variable {a : Actions S} {b : Actions T} {f g : S → T}

theorem map_phase {op : Code S (Except ForOf.Fault A)} {op' : Code T (Except ForOf.Fault A)}
    {k : A → Code S Head} {k' : A → Code T Head} (phase : ClassicFor.Phase)
    (start : StoreMap f g op op') (ok : ∀ x, StoreMap g g (k x) (k' x)) :
    StoreMap f g (bindPhase phase op k) (bindPhase phase op' k') := by
  unfold bindPhase
  apply start.bind
  intro r
  cases r with
  | ok value => exact ok value
  | error => exact StoreMap.done _ _

theorem Simulation.enter_map (sim : Simulation f g a b) :
    StoreMap f g (enter a) (enter b) :=
  map_phase _ sim.init fun _ => map_phase _ sim.copy fun _ => StoreMap.done _ _

theorem Simulation.after_map (sim : Simulation f g a b) (labels prior exit) :
    StoreMap g g (after a labels prior exit) (after b labels prior exit) := by
  rw [after,after]
  cases exit.continues labels with
  | false => exact StoreMap.done _ _
  | true =>
    exact map_phase _ sim.copy fun _ => map_phase _ sim.increment fun _ => StoreMap.done _ _

theorem Simulation.step_map (sim : Simulation f g a b) (labels prior) :
    StoreMap g g (step a labels prior) (step b labels prior) := by
  unfold step
  apply map_phase _ sim.test
  intro val
  cases Objects.Properties.truthy val with
  | false => exact StoreMap.done _ _
  | true => exact sim.body.bind (sim.after_map labels prior)

open Flow.LinearRecurrence (prefixCode)

theorem Simulation.prefix_map (sim : Simulation f g a b) (labels n q) :
    StoreMap g g (prefixCode (step a labels) n q) (prefixCode (step b labels) n q) := by
  induction n generalizing q with
  | zero => exact StoreMap.done _ _
  | succ n ih =>
    cases q with
    | inl => exact fun _ => rfl
    | inr => exact (sim.step_map _ _).bind ih

theorem Simulation.heads_map (sim : Simulation f g a b) (labels n) :
    StoreMap f g (heads a labels n) (heads b labels n) :=
  sim.enter_map.bind (sim.prefix_map labels n)

theorem Simulation.execution {labels : List String} {n : Nat} {s : S}
    {r : ClassicFor.Final T} (sim : Simulation f g a b) :
    Execution b labels n (f s) r ↔
      ∃ u, Execution a labels n s ⟨r.phase,r.exit,u⟩ ∧ g u = r.state := by
  rw [← heads_iff,(sim.heads_map labels n).trace]
  exact exists_congr fun u => and_congr (heads_iff (r := ⟨r.phase,r.exit,u⟩)) Iff.rfl

theorem Simulation.reflected {labels : List String} {n : Nat} {s : S}
    {r : ClassicFor.Final S} (sim : Simulation f g a b) (cancel : ∀ u v, g u = g v → u = v) :
    Execution b labels n (f s) ⟨r.phase,r.exit,g r.state⟩ ↔ Execution a labels n s r := by
  rw [← heads_iff,← heads_iff]
  exact (sim.heads_map labels n).reflected cancel

end JsProof.Test262.ClassicForComposition
