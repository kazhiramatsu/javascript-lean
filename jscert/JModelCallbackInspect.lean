import JModelCallbackPost
import Test262ArrayOrder
import Test262ArrayFormals
import Test262ArrayZero

/-!
Project the source checks on traversal order, early termination and
formal arity to traces retaining the actual prior log and final heap.
The extra property reads are consequences of the source assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CallbackInspect
open Test262 CallbackSegment
open Objects.ArrayCallback (Event Trail)
open IteratorCells.Id (source global arrayProto)
open GeneratorMeta (num flag)
open Objects.Assign (lengthKey indexKey)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {helper mode : Bool} {src : String} {tr : Trail IteratorCells.State}

namespace Order
open Test262.ArrayOrder

def Slots (p : ArrayOrder.Program) (tr : Trail IteratorCells.State) :=
  ∀ i n checks, p.goal = .slots n checks → tr.result = .normal (.object i) →
    Objects.Get IteratorCells.invoke tr.heap i lengthKey (.object i) tr.heap.nodes.length
      (.normal (num n),tr.heap) ∧
    ∀ x ∈ checks, Objects.Get IteratorCells.invoke tr.heap i (indexKey x.1) (.object i)
      tr.heap.nodes.length (.normal (flag x.2),tr.heap)

def Seen (p : ArrayOrder.Program) (tr : Trail IteratorCells.State) :=
  ∃ h, p.setup = some h ∧ ArrayPrepare.available p.method h source = true ∧
    Bounded (ops p) h (request p) p.input.length tr ∧ Ordered p tr ∧
    observed p tr = true ∧ Slots p tr

theorem seen_iff {p} : Seen p tr ↔ Complete p tr := by
  constructor
  · rintro ⟨h,setup,method,run,order,goal,_⟩
    obtain ⟨exec,cap⟩ := bounded_iff.mp run
    exact ⟨h,setup,method,exec,order,cap,goal⟩
  · rintro ⟨h,setup,method,exec,order,cap,goal⟩
    refine ⟨h,setup,method,bounded_iff.mpr ⟨exec,cap⟩,order,goal,?_⟩
    intro i n xs slots obj
    rw [observed,obj,slots] at goal
    exact slot_claims (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp goal).2).1

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ tr, Seen p tr) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => seen_iff.symm

end Order

namespace Formals
open Test262.ArrayFormals

def Seen (p : ArrayFormals.Program) (tr : Trail IteratorCells.State) :=
  ∃ h, p.setup = some h ∧ usable p h = true ∧
    Bounded (ops p) h (request p) (Defaults.arity p.formals) tr ∧ success tr = true ∧
    Objects.Get IteratorCells.invoke tr.heap global resultKey (.object global)
      tr.heap.nodes.length (.normal (flag true),tr.heap) ∧
    ∀ ev ∈ tr.events, ev.index < Defaults.arity p.formals ∧ ∀ fn, ev.call = some fn → Called p ev fn

theorem seen_iff {p} : Seen p tr ↔ Complete p tr := by
  constructor
  · rintro ⟨h,setup,method,run,goal,_,calls⟩
    exact ⟨h,setup,method,(bounded_iff.mp run).1,goal,calls⟩
  · rintro ⟨h,setup,method,exec,goal,calls⟩
    exact ⟨h,setup,method,bounded_iff.mpr ⟨exec,(visits setup method exec).bound⟩,
      goal,result_read goal,calls⟩

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ tr, Seen p tr) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => seen_iff.symm

end Formals

namespace Zero
open Test262.ArrayZero

def Seen (p : ArrayZero.Program) (tr : Trail IteratorCells.State) :=
  ∃ i h, p.setup = some (i,h) ∧ ArrayInherited.lookup p.method p.receiver.direct i h = true ∧
    Bounded (ops p i) h (request p i) p.bound tr ∧ Observed p tr ∧
    (p.receiver.direct = false → p.method = .map →
      tr.events = [] ∧ ∃ j, tr.result = .normal (.object j) ∧
        tr.heap.node j = some (Objects.Arrays.build (some arrayProto) 0 []) ∧
        allocated tr.heap j = true)

theorem seen_iff {p} : Seen p tr ↔ Complete p tr := by
  constructor
  · rintro ⟨i,h,setup,method,run,goal,_⟩
    obtain ⟨exec,cap⟩ := bounded_iff.mp run
    exact ⟨i,h,setup,method,exec,cap,goal⟩
  · intro ok
    obtain ⟨i,h,setup,method,exec,cap,goal⟩ := ok
    exact ⟨i,h,setup,method,bounded_iff.mpr ⟨exec,cap⟩,goal,
      no_visits ⟨i,h,setup,method,exec,cap,goal⟩⟩

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ tr, Seen p tr) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => seen_iff.symm

end Zero
end JsProof.JSCert.Registered.CallbackInspect
