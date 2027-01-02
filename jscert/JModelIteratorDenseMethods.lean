import JModelIteratorDenseArray

/-!
Each entry allocates a distinct closure. Select the entire method list only after all allocations. Both the relational and executable versions agree on the retained heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorDense
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open Iteration.Indexed (plain Collected collect)
open IteratorPlan (Apply)
open IteratorPass (layout)
open IteratorTrace (arrayProto)
open Flow.Linear (isolate isolate_trace)
variable {u : Memory} {xs ys : List V} {actions : List Apply}
def closure (_ : Apply) : Code Memory V :=
  (FromClient.allocate IteratorShape.ordinaryFunction).bind fun i => .done (.object i)

def install := Flow.Events.compile closure

theorem installed :
    Ends (install actions) h xs t ↔ IteratorLazy.Installed h actions xs t := by
  induction actions generalizing xs h with
  | nil =>
    constructor
    · intro ran; cases relation.mp ran; exact .nil
    · intro ran; cases ran; exact relation.mpr .done
  | cons q qs ih =>
    constructor
    · intro ran
      obtain ⟨x,u,vs,step,rest,rfl⟩ := Flow.Events.cons.mp (relation.mp ran)
      obtain ⟨i,_,made,done⟩ := Flow.Runs.bind_iff.mp step
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp done
      exact .cons (IteratorConsumerVM.allocate_iff.mp (relation.mpr made))
        (ih.mp (relation.mpr rest))
    · intro ran
      cases ran with
      | cons made rest =>
        exact relation.mpr (Flow.Events.cons.mpr ⟨_,_,_,
          .bind (relation.mp (IteratorConsumerVM.allocate_iff.mpr made)) .done,
          relation.mp (ih.mpr rest),rfl⟩)

theorem install_checked :
    Ends (install actions) h xs t ↔ IteratorLazy.install h actions = (xs,t) := by
  rw [installed]
  refine ⟨?_,IteratorLazy.installed⟩
  intro generated
  induction generated with
  | nil => rfl
  | cons made rest ih =>
    rw [IteratorLazy.install,made]
    dsimp only
    rw [ih]

theorem ordered (generated : Ends (install actions) h xs t) :
    xs = (List.range' h.nodes.length actions.length).map Objects.Value.object ∧
    t.nodes.length = h.nodes.length + actions.length := by
  replace generated := installed.mp generated
  induction generated with
  | nil => exact ⟨rfl,rfl⟩
  | @cons id mid qs ids u h q made _ ih =>
    cases made
    obtain ⟨order,count⟩ := ih
    rw [List.length_cons,List.range'_succ,List.map_cons]
    change ids = (List.range' (h.nodes ++ [IteratorShape.ordinaryFunction]).length qs.length).map _ at order
    change u.nodes.length = (h.nodes ++ [IteratorShape.ordinaryFunction]).length + qs.length at count
    rw [List.length_append] at order count
    exact ⟨congrArg (List.cons _) order,count.trans (by
      change h.nodes.length + 1 + qs.length = _
      rw [Nat.add_assoc,Nat.add_comm 1])⟩

def methods (actions : List Apply) := (install actions).bind select

theorem methods_iff :
    Ends (methods actions) h () t ↔ IteratorLazy.Methods h actions t := by
  rw [methods,AsyncMachine.bind]
  exact exists_congr fun _ => exists_congr fun _ => and_congr installed select_iff

theorem methods_checked :
    Ends (methods actions) h () t ↔ IteratorLazy.methods h actions = some t := by
  refine ⟨?_,fun ok => methods_iff.mpr (IteratorLazy.prepared ok)⟩
  intro ran
  obtain ⟨ids,u,first,last⟩ := AsyncMachine.bind.mp ran
  rw [IteratorLazy.methods,install_checked.mp first]
  exact select_checked.mp last

end JsProof.JSCert.Registered.IteratorDense
