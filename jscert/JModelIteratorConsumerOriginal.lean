import JModelIteratorConsumerRelations

/-!
Each source attempt corresponds to input evaluation, a projected receiver boundary, and actual method execution with its checked outcome. Keep the original freedom in the allocation boundary explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConsumerVM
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
open IteratorApply (Env)
open IteratorInputs (userNext)
open IteratorPlan (hidden iterProto)
open IteratorConsumer (Mode Receiver plain mapper)
open Keyed.Constructor (nextKey valueKey)
variable {fn : ObjectId} {cls : Option ObjectId} {v : V} {recv : Receiver}
variable {s u : IteratorApply.Env} {xs : List IteratorConsumer.Attempt}

inductive Steps (cls : Option ObjectId) :
    IteratorApply.Env → List IteratorConsumer.Attempt → IteratorApply.Env → Prop where
  | nil {s : IteratorApply.Env} : Steps cls s [] s
  | cons {a : IteratorConsumer.Attempt} {s t : IteratorApply.Env} {v : V} {recv : Receiver}
      {z : Memory} {rest : List IteratorConsumer.Attempt} {u : IteratorApply.Env} :
      Ends (IteratorApply.demand a.input) s (.normal v) t → Boundary t.heap v cls recv →
      Consumed (IteratorConsumer.context v recv cls) recv cls (.typeError,z) →
      a.typeError = true → Steps cls {t with heap := z} rest u → Steps cls s (a::rest) u

theorem steps_iff : Steps cls s xs u ↔ IteratorConsumer.Steps cls s xs u := by
  constructor
  · intro steps
    induction steps with
    | nil => exact .nil
    | cons input made called ok _ ih =>
      exact .cons (IteratorApply.demand_iff.mp input) (projected.mp made)
        (consumed_iff.mp called) ok ih
  · intro steps
    induction steps with
    | nil => exact .nil
    | cons input made called ok _ ih =>
      exact .cons (IteratorApply.demand_iff.mpr input) (projected.mpr made)
        (consumed_iff.mpr called) ok ih

theorem weaken (ran : Ends (schedule cls xs) s () u) : Steps cls s xs u := by
  induction xs generalizing s with
  | nil => cases Flow.Series.empty.mp (relation.mp ran); exact .nil
  | cons a xs ih =>
    obtain ⟨mid,first,last⟩ := Flow.Series.cons.mp (relation.mp ran)
    obtain ⟨v,t,input,recv,z,made,used,ok,rfl⟩ := step_iff.mp (relation.mpr first)
    exact .cons input (within made) (consumed used) ok (ih (relation.mpr last))

def Original (p : IteratorConsumer.Program) : Prop :=
  ∃ cls h u, Ends (start p.mode) IteratorInputs.start cls h ∧ Steps cls ⟨h,none,[]⟩ p.body u

theorem original_iff {p : IteratorConsumer.Program} :
    Original p ↔ IteratorConsumer.Verified p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr start_iff steps_iff

theorem conservative {p : IteratorConsumer.Program} (ok : Checked p) : Original p := by
  obtain ⟨cls,h,u,boot,steps⟩ := ok
  exact ⟨cls,h,u,boot,weaken steps⟩

end JsProof.JSCert.Registered.IteratorConsumerVM
