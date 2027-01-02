import JModelIteratorAdapterContrast

/-!
Compare invalid inputs, paired identities, and wrapper observations. Each branch uses the same conversion method and realm.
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

def Plan (fixed : Bool) : IteratorAdapt.Program → Prop
  | .invalid qs => ∃ t, Series.Path (Error fixed) IteratorAdapt.start qs t
  | .identity spec xs => ∃ src t a u, Construct spec src ∧ Same fixed src t ∧
      ArrayInput t xs a ∧ Same fixed a u
  | .wrapper spec q => ∃ src t, Construct spec src ∧ Compare fixed src q t

theorem original_iff : IteratorAdapt.Verified p ↔ Plan false p := by
  cases p with
  | invalid => exact exists_congr fun _ => rejected
  | identity =>
    exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => and_congr construct_iff.symm
        (and_congr same_iff.symm (and_congr array_iff.symm same_iff.symm))
  | wrapper =>
    exact exists_congr fun _ => exists_congr fun _ =>
      and_congr construct_iff.symm compare_iff.symm

theorem check_iff : Plan true p ↔ IteratorAdapt.check p = true := by
  cases p with
  | invalid qs =>
    constructor
    · rintro ⟨z,path⟩
      rw [IteratorAdapt.check,reject_checked.mp path]
      rfl
    · intro ok
      cases ran : IteratorAdapt.rejectAll IteratorAdapt.start qs with
      | none => rw [IteratorAdapt.check,ran] at ok; cases ok
      | some z => exact ⟨z,reject_checked.mpr ran⟩
  | identity spec items =>
    constructor
    · rintro ⟨src,t,a,u,init,first,made,last⟩
      have seq : IteratorAdapt.both spec items = some u :=
        Assign.bind_some_iff.mpr ⟨src,construct_iff.mp init,Assign.bind_some_iff.mpr
          ⟨t,same_checked.mp first,Assign.bind_some_iff.mpr
            ⟨a,array_iff.mp made,same_checked.mp last⟩⟩⟩
      rw [IteratorAdapt.check,seq]
      rfl
    · intro ok
      cases ran : IteratorAdapt.both spec items with
      | none => rw [IteratorAdapt.check,ran] at ok; cases ok
      | some u =>
        obtain ⟨src,init,rest⟩ := Assign.bind_some_iff.mp ran
        obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨a,made,last⟩ := Assign.bind_some_iff.mp rest
        exact ⟨src,t,a,u,construct_iff.mpr init,same_checked.mpr first,array_iff.mpr made,
          same_checked.mpr last⟩
  | wrapper spec q =>
    constructor
    · rintro ⟨src,t,init,ran⟩
      rw [IteratorAdapt.check,construct_iff.mp init,Option.bind_some,compare_checked.mp ran]
      rfl
    · intro ok
      cases init : IteratorAdapt.source spec with
      | none => rw [IteratorAdapt.check,init] at ok; cases ok
      | some src =>
        cases ran : IteratorAdapt.observe src q with
        | none => rw [IteratorAdapt.check,init,Option.bind_some,ran] at ok; cases ok
        | some t => exact ⟨src,t,construct_iff.mpr init,compare_checked.mpr ran⟩

theorem errors (ran : Series.Path (Error true) s qs z) : Series.Path (Error false) s qs z := by
  induction qs generalizing s with
  | nil => exact Series.empty.mpr (Series.empty.mp ran)
  | cons _ _ ih =>
    obtain ⟨u,⟨v,t,h,got,converted,last⟩,rest⟩ := Series.cons.mp ran
    exact Series.cons.mpr ⟨u,⟨v,t,h,got,project converted,last⟩,ih rest⟩

theorem conservative (ok : Plan true p) : Plan false p := by
  cases p with
  | invalid => obtain ⟨z,ran⟩ := ok; exact ⟨z,errors ran⟩
  | identity =>
    obtain ⟨src,t,a,u,init,⟨w,first,same⟩,made,⟨x,last,identity⟩⟩ := ok
    exact ⟨src,t,a,u,init,⟨w,project first,same⟩,made,⟨x,project last,identity⟩⟩
  | wrapper =>
    obtain ⟨src,t,init,before,w,ran,compare,last⟩ := ok
    exact ⟨src,t,init,projected before,w,project ran,compare,projected last⟩

end JsProof.JSCert.Registered.IteratorAdapters
