import JModelModuleLogic
import FlowModuleDeferredGraphRead
import JModelModuleSyncCheck
import JModelModuleDeliveryQueue
import Test262ModuleDelivery

/-!
Gather whole asynchronous dependencies before delivery and retain the
drained job sequence as a witness. Reading "then" preserves the handler
state. A regular property access can run the target in the same world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DeliveryWalk

attribute [local congr] ModuleLogic.witness
open Test262
open ModuleDeferredGraph (World Context visits inputs quiet)
open ModuleDeferredGraphComposition (Graph Initial Walks Drained)
open Flow.Linear (machine)
open Flow (Runs)
variable {p : ModuleDelivery.Program} {v : ModuleDelivery.Visit} {t : Context}
  {g : Graph} {w : World} {seen todo xs : List String}

def Kept (g : Graph) (w : World) (seen todo xs : List String) :=
  ∃ fuel, Runs machine (ModuleDeferredGraphComposition.gather g fuel seen todo) w xs w

theorem kept_iff : Kept g w seen todo xs ↔ ModuleDeferredGraph.Gathers g w seen todo xs := by
  simp only [Kept,Flow.Linear.runs_iff,ModuleDeferredGraphComposition.gather_eq]
  constructor
  · rintro ⟨n,got⟩
    cases h : ModuleDeferredGraph.gather g w n seen todo with
    | none => rw [h] at got; cases got
    | some ys => rw [h] at got; cases got; exact ModuleDeferredGraph.gathered h
  · intro h
    suffices ∃ fuel, ModuleDeferredGraph.gather g w fuel seen todo = some xs by
      obtain ⟨n,eq⟩ := this
      exact ⟨n, by rw [eq]; rfl⟩
    induction h with
    | empty => exact ⟨1,rfl⟩
    | done head _ ih | first head _ ih | next head _ ih =>
      obtain ⟨n,eq⟩ := ih
      refine ⟨n+1,?_⟩
      rw [ModuleDeferredGraph.gather,head]
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [eq]
      <;> rfl

def Prepared (p : ModuleDelivery.Program) (v : ModuleDelivery.Visit) :=
  Initial p.graph v.initial ∧ Kept p.graph v.initial [] [p.entry.target] v.list ∧
    Walks p.graph v.initial (visits v.list []) v.launched ∧
    ∃ jobs, Drained v.launched jobs v.complete

theorem prepared_iff : Prepared p v ↔ ModuleDelivery.Prepared p v := by
  rw [Prepared,ModuleDeferredGraphComposition.initial_iff,kept_iff,
    ModuleDeferredGraphComposition.walks_iff,ModuleDeferredGraphComposition.drains_iff]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.start,h.gathered,h.run,h.drained⟩⟩

def Access (p : ModuleDelivery.Program) (v : ModuleDelivery.Visit) (t : Context) :=
  ∃ value, Runs machine (ModuleDeferredGraphComposition.read p.graph p.entry.binding p.entry.key)
    (p.handler v.complete) value t

theorem access_iff : Access p v t ↔ ∃ value, p.action v.complete = some (t,value) := by
  simp only [Access,ModuleDeferredGraphComposition.read_iff,ModuleDelivery.Program.action]

def Results (p : ModuleDelivery.Program) (v : ModuleDelivery.Visit) (t : Context) :=
  v.list.length ≤ 1 ∧ p.entry.count.getD 0 = 0 ∧
    DeliveryQueue.Chained p.entry.count.isSome (!v.list.isEmpty) ∧
    Runs machine (ModuleDeferredGraphComposition.read p.graph p.entry.binding "then")
      (p.handler v.complete) (.scalar .undef) (p.handler v.complete) ∧
    v.complete.events = some p.entry.before ∧
    SyncCheck.Answer (inputs p.graph v.complete) [] [p.entry.target] true ∧
    Walks p.graph v.complete [.visit p.entry.target []] t.world ∧
    (quiet t.world = true ∧ t.world.finished.contains p.entry.target = true) ∧
    t.world.events = some p.entry.after

theorem results_iff : Results p v t ↔ ModuleDelivery.Observed p v t := by
  rw [Results,DeliveryQueue.chained_iff,ModuleDeferredGraphComposition.read_iff,
    SyncCheck.answer_iff,ModuleDeferredGraphComposition.walks_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩; exact ⟨a,b,c,d,e,f,g,h,i⟩
  · intro h; exact ⟨h.bound,h.count,h.chained,h.noThen,h.before,h.ready,h.triggered,h.settled,h.after⟩

end JsProof.JSCert.Registered.DeliveryWalk
