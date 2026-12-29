import Test262IteratorQuota
import Test262IteratorCrossBrand
import Test262IteratorValidate

/-! The active phase lives in the running machine, while the saved
frame still records the suspended state from which it started.
Reentry reads the active phase. An extracted unbound method fails
receiver validation even when its original helper is idle. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorNestedResume
open Objects
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell Frame data Registers root)
open IteratorPlan (staticRead static_get)
open Keyed.Constructor (nextKey)
open Iteration.Helper (immediate Machine Resumed)

def Read (h : Memory) (id : ObjectId) := ∀ ops : Calls Cell,
  Get ops h id nextKey (.object id) h.nodes.length (.normal (.object IteratorTrace.nextFn),h)

def executing (h : Memory) : Bool :=
  match h.extra.phase with
  | .executing => true
  | _ => false

def nested (h : Memory) (id : ObjectId) : Option IteratorTrace.Response := do
  guard (decide (staticRead h id nextKey = some (.object IteratorTrace.nextFn)))
  let _ ← (data h).frames.lookup id
  guard (executing h)
  immediate root h .next

def Rejected (h : Memory) (id : ObjectId) (out : IteratorTrace.Response) :=
  Read h id ∧ (∃ f, (data h).frames.lookup id = some f) ∧ h.extra.phase = .executing ∧
  out = (.typeError,h) ∧ ∀ m : Machine Registers, Resumed m h .next out

theorem rejected {h id out} (ok : nested h id = some out) : Rejected h id out := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,slot,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,test,replied⟩ := Assign.bind_some_iff.mp rest
  have active := guarded test
  have phase : h.extra.phase = .executing := by
    unfold executing at active
    split at active <;> first | assumption | cases active
  rw [immediate,phase] at replied
  cases replied
  exact ⟨static_get (of_decide_eq_true (guarded read)),⟨f,slot⟩,phase,rfl,fun _ => .busy phase⟩

def extracted (h : Memory) (id : ObjectId) (receiver : V) : Option IteratorTrace.Response := do
  guard (decide (staticRead h id nextKey = some (.object IteratorTrace.nextFn)))
  guard (decide (receiver = .undef))
  if IteratorObjects.accepts id receiver then none else return (.typeError,h)

theorem without_receiver {h id receiver out} (ok : extracted h id receiver = some out) :
    Read h id ∧ receiver = .undef ∧ out = (.typeError,h) ∧
      ∀ src kind, IteratorObjects.validate src kind receiver = .typeError := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,invalid,rest⟩ := Assign.bind_some_iff.mp rest
  have eq := of_decide_eq_true (guarded invalid)
  subst receiver
  split at rest
  · cases rest
  · cases rest
    exact ⟨static_get (of_decide_eq_true (guarded read)),rfl,rfl,
      fun _ _ => IteratorObjects.refused rfl _⟩

def unbound (xs : List Nat) : Option IteratorTrace.Response := do
  let (id,t) ← IteratorCrossBrand.mapped IteratorCrossBrand.initial xs
  extracted t id .undef

theorem before_callback {xs out} (ok : unbound xs = some out) :
    ∃ id t, IteratorCrossBrand.Mapped IteratorCrossBrand.initial xs id t ∧
      Read t id ∧ out = (.typeError,t) ∧
      ∀ src kind, IteratorObjects.validate src kind .undef = .typeError := by
  obtain ⟨⟨id,t⟩,built,call⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨read,_,fault,all⟩ := without_receiver call
  exact ⟨id,t,IteratorCrossBrand.mapping built,read,fault,all⟩

end JsProof.Test262.IteratorNestedResume
