import JModelIteratorAdapterSource
import JModelIteratorDenseArguments
import JModelSeries

/-!
An invalid primitive and an object containing an invalid iterator method take distinct argument paths. Every TypeError advances the shared heap before the next expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorAdapters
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
open IteratorAdapt (ClassSpec Source Bad Contrast Test)
open IteratorPlan (iterProto iterCtor hidden)
open IteratorShape (fromId ordinaryFunction functionProto)
open IteratorStream (iteratorKey listProto)
open Iteration.From (Handle)
open IteratorFrom (initial cfg)
open IteratorObserved (Field)
variable {fixed yes derived : Bool} {spec : ClassSpec} {src : Source} {mark : Test}
  {j c : ObjectId} {v : V} {w : Handle} {exit : Objects.Completion Handle} {q : Contrast}
variable {s u z : IteratorApply.Env} {bad : Bad} {qs : List Bad}
  {p : IteratorAdapt.Program}
open IteratorDense (value value_iff)
open IteratorAdapt (Rejected rejectAll argument)
open IteratorApply (heap embedded)
open IteratorConsumerVM (allocate_iff)

def input (bad : Bad) : Code IteratorApply.Env V :=
  (value bad.value).bind fun v =>
    if bad.field then
      (heap.embed (FromClient.allocate
        {prototype := some root,properties := [(iteratorKey,.fresh v)]})).bind fun i =>
          .done (.object i)
    else .done v

theorem input_iff : Ends (input bad) s v u ↔ argument s bad = some (v,u) := by
  rw [input,AsyncMachine.bind]
  constructor
  · rintro ⟨x,w,got,next⟩
    rw [argument,value_iff.mp got]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases mode : bad.field with
    | false =>
      rw [mode] at next
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (relation.mp next)
      rfl
    | true =>
      rw [mode,ite_eq_left rfl,AsyncMachine.bind] at next
      obtain ⟨i,t,made,done⟩ := next
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (relation.mp done)
      obtain ⟨h,alloc,eq⟩ := embedded.mp made
      cases allocate_iff.mp alloc
      cases eq
      rfl
  · intro ok
    obtain ⟨⟨tag,w⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal x =>
      refine ⟨x,w,value_iff.mpr ran,?_⟩
      cases mode : bad.field with
      | false => rw [mode] at rest; cases rest; exact relation.mpr .done
      | true =>
        rw [mode] at rest
        cases rest
        rw [ite_eq_left rfl,AsyncMachine.bind]
        exact ⟨_,_,embedded.mpr ⟨_,allocate_iff.mpr rfl,rfl⟩,relation.mpr .done⟩
    | _ => cases rest

def Error (fixed : Bool) (s : IteratorApply.Env) (bad : Bad) (z : IteratorApply.Env) :=
  ∃ v t h, Ends (input bad) s v t ∧
    Convert fixed (IteratorFrom.hooks {}) t.heap v .typeError h ∧ z = {t with heap := h}

theorem rejected :
    IteratorAdapt.Rejected s qs z ↔ Series.Path (Error false) s qs z := by
  refine Series.by_steps ?_ ?_
  · intros
    constructor
    · intro path; cases path; rfl
    · rintro rfl; exact .nil
  · intros
    constructor
    · intro path
      cases path with
      | cons start ran rest =>
        exact ⟨_,⟨_,_,_,input_iff.mpr start,convert_iff.mpr ran,rfl⟩,rest⟩
    · rintro ⟨_,⟨v,t,h,start,ran,rfl⟩,rest⟩
      exact .cons (input_iff.mp start) (convert_iff.mp ran) rest

theorem reject_checked :
    Series.Path (Error true) s qs z ↔ rejectAll s qs = some z := by
  induction qs generalizing s with
  | nil => rw [Series.empty,rejectAll,Option.some.injEq]
  | cons bad qs ih =>
    rw [Series.cons,rejectAll]
    constructor
    · rintro ⟨_,⟨v,t,h,start,ran,rfl⟩,rest⟩
      rw [input_iff.mp start]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [convert_checked.mp ran]
      exact ih.mp rest
    · intro ok
      obtain ⟨⟨v,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨tag,h⟩,ran,last⟩ := Assign.bind_some_iff.mp rest
      cases tag with
      | typeError =>
        exact ⟨_,⟨v,t,h,input_iff.mpr got,convert_checked.mpr ran,rfl⟩,ih.mpr last⟩
      | _ => cases last

end JsProof.JSCert.Registered.IteratorAdapters
