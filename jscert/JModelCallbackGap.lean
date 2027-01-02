import JModelCallbackEvent
import Test262ArrayInherited
import Test262ArraySparse

/-!
Expand a sparse certificate to the full machine log. All budgets at
least as large as that log produce the same completion and heap. A
smaller budget cannot produce any alternative completion. This does
not assume completeness of the optimized sparse evaluator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CallbackGap
open Test262 CallbackSegment
open Objects.ArrayCallback (Trail)
open GeneratorMeta (num)
open IteratorCells.Id (source)
open IteratorCells (Memory)
variable {W Q R S : Type} {sys : Flow.System W Q R} {s : W}
  {helper mode : Bool} {src : String} {z : Memory}

def Exact (ops : Objects.ArrayCallback.Ops S) (h : Objects.Heap S)
    (r : Objects.ArrayCallback.Request) (tr : Trail S) :=
  ∀ fuel actual, Bounded ops h r fuel actual ↔ actual = tr ∧ tr.events.length ≤ fuel

theorem exact_iff {ops : Objects.ArrayCallback.Ops S} {h r tr} :
    Exact ops h r tr ↔ Whole ops h r tr := by
  constructor
  · intro ok
    exact ((ok tr.events.length tr).mpr ⟨rfl,Nat.le_refl _⟩).whole
  · intro run fuel actual
    constructor
    · intro hit
      exact ⟨hit.whole.unique run,run.required.mp ⟨actual,hit⟩⟩
    · rintro ⟨rfl,room⟩; exact bounded_iff.mpr ⟨whole_iff.mp run,room⟩

namespace Sparse
open Test262.ArraySparse

def Seen (p : ArraySparse.Program) (z : Memory) :=
  ∃ h v tr, p.setup = some h ∧ Prepared p.input (empty p.method p.body.variables) h ∧
    ArrayPrepare.available p.method h source = true ∧
    Exact (ops p) h (request p) tr ∧ tr.result = .normal v ∧ tr.heap = z ∧
    z.extra.bad = false ∧ p.body.check z v = true ∧
    ∀ ev ∈ tr.events, ∀ fn, ev.call = some fn →
      arity fn.args = some (num (if p.method.folds then 4 else 3))

theorem seen_iff {p} : Seen p z ↔ Complete p z := by
  constructor
  · rintro ⟨h,v,tr,setup,prep,found,hit,result,heap,valid,test,_⟩
    exact ⟨h,v,setup,prep,found,⟨tr,whole_iff.mp (exact_iff.mp hit),Prod.ext result heap⟩,
      valid,test⟩
  · rintro ⟨h,v,setup,prep,found,⟨tr,exec,eq⟩,valid,test⟩
    exact ⟨h,v,tr,setup,prep,found,exact_iff.mpr (whole_iff.mpr exec),
      congrArg Prod.fst eq,congrArg Prod.snd eq,valid,test,fun _ mem _ => event_arity exec mem⟩

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ z, Seen p z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => seen_iff.symm

end Sparse

namespace Inherited
open Test262.ArrayInherited

def Seen (p : ArrayInherited.Program) (z : Memory) :=
  ∃ i h v tr, p.setup = some (i,h) ∧ ArrayInherited.lookup p.method p.shape.direct i h = true ∧
    Exact (ops p i) h (request p i) tr ∧ tr.result = .normal v ∧ tr.heap = z ∧
    z.extra.bad = false ∧ p.claim.check z v = true ∧
    ∀ xs ev ys fn, tr.events = xs ++ ev :: ys → ev.call = some fn →
      ∃ hit : Site (ops p i) h (request p i) tr xs ev ys,
      ∃ x before result,
        hit.loop.probe hit.live ev.index = some (.normal (some x),before) ∧
        fn.args = [x,num ev.index,.object i] ∧ answer p.fn before x (num ev.index) = some result ∧
        invoke p.fn i before fn = some result

theorem seen_iff {p} : Seen p z ↔ Complete p z := by
  constructor
  · rintro ⟨i,h,v,tr,setup,found,run,result,heap,valid,test,_⟩
    exact ⟨i,h,v,setup,found,⟨tr,whole_iff.mp (exact_iff.mp run),Prod.ext result heap⟩,valid,test⟩
  · rintro ⟨i,h,v,setup,found,⟨tr,exec,eq⟩,valid,test⟩
    have run := whole_iff.mpr exec
    refine ⟨i,h,v,tr,setup,found,exact_iff.mpr run,congrArg Prod.fst eq,
      congrArg Prod.snd eq,valid,test,?_⟩
    intro xs ev ys fn order sent
    obtain ⟨hit⟩ := run.at_event order
    obtain ⟨x,before,out,after,probe,plan,call,_⟩ := hit.invoked sent
    obtain ⟨value,index,args,body⟩ := (receiver (fn := p.fn) (id := i) call).2
    have pair : x = value ∧ num ev.index = index := by
      unfold Objects.ArrayCallback.Loop.callFor at plan
      split at plan
      · obtain ⟨_,_,same⟩ := Objects.Assign.map_some plan
        cases same; cases args
      · cases plan
        exact ⟨(List.cons.inj args).1,(List.cons.inj (List.cons.inj args).2).1⟩
    obtain ⟨rfl,rfl⟩ := pair
    exact ⟨hit,x,before,(out,after),probe,args,body,call⟩

theorem file : Pass helper mode src ↔ Accepted sys s lexAll parse mode src
    (fun p => helper = false ∧ ∃ z, Seen p z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => seen_iff.symm

end Inherited
end JsProof.JSCert.Registered.CallbackGap
