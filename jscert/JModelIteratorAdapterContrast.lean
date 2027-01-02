import JModelIteratorAdapterInvalid

/-!
Compare the source and handle identities after conversion and relate the same precondition and postcondition tests to both lookup policies.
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
open GeneratorMeta (guarded)

def Adapt (fixed : Bool) (s : Source) (w : Handle) (t : Memory) :=
  Convert fixed (IteratorFrom.hooks s.env) s.heap (.object s.receiver) (.normal w) t

def Same (fixed : Bool) (s : Source) (t : Memory) :=
  ∃ w, Adapt fixed s w t ∧ s.receiver = w.id

theorem same_iff : Same false src t ↔ IteratorAdapt.Same src t :=
  exists_congr fun _ => and_congr convert_iff Iff.rfl

theorem same_checked : Same true src t ↔ IteratorAdapt.same src = some t := by
  constructor
  · rintro ⟨w,ran,eq⟩
    rw [IteratorAdapt.same,IteratorAdapt.adapt,convert_checked.mp ran]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [eq]
    simp only [decide_eq_true_eq,guard,ite_true]
    rfl
  · intro ok
    obtain ⟨⟨status,z⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    cases status with
    | normal w =>
      obtain ⟨_,id,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨w,convert_checked.mpr ran,of_decide_eq_true (guarded id)⟩
    | _ => cases rest

def Compare (fixed : Bool) (s : Source) (q : Contrast) (t : Memory) :=
  Probe fixed s.heap s.receiver q.before q.test ∧
  ∃ w, Adapt fixed s w t ∧
    decide (s.receiver ≠ w.id) = q.different ∧ Probe fixed t w.id q.after q.test

theorem compare_iff : Compare false src q t ↔ IteratorAdapt.Observed src q t :=
  and_congr inspect_iff (exists_congr fun _ => and_congr convert_iff
    (and_congr Iff.rfl inspect_iff))

theorem compare_checked : Compare true src q t ↔ IteratorAdapt.observe src q = some t := by
  constructor
  · rintro ⟨before,w,ran,different,after⟩
    rw [IteratorAdapt.observe,IteratorAdapt.adapt,convert_checked.mp ran]
    refine Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
    · rw [decide_eq_true (strict_probe.mp before)]
      rfl
    refine Assign.bind_some_iff.mpr ⟨_,rfl,Assign.bind_some_iff.mpr ⟨(),?_,
      Assign.bind_some_iff.mpr ⟨(),?_,rfl⟩⟩⟩
    · rw [decide_eq_true different]; rfl
    · rw [decide_eq_true (strict_probe.mp after)]; rfl
  · intro ok
    obtain ⟨_,before,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tag,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
    cases tag with
    | normal w =>
      obtain ⟨_,id,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨_,after,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨strict_probe.mpr (of_decide_eq_true (guarded before)),w,convert_checked.mpr ran,
        of_decide_eq_true (guarded id),strict_probe.mpr (of_decide_eq_true (guarded after))⟩
    | _ => cases rest

end JsProof.JSCert.Registered.IteratorAdapters
