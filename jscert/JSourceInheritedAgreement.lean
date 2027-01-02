import JSourceInheritedDisjoint

/-! Exact agreement across the original reference, the guarded execution,
      and the corrected Get. Each derivation must have the very same output. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}

def Inherited.Shared (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) : Prop :=
  ∃ out, DataGet.Both cfg (.expr st cx (F.spec_object_get_2 l key) out) ∧
    StringGet.Call cfg (.expr st cx (F.spec_object_get_2 l key) out)

theorem Inherited.same_iff (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx) :
    Inherited.Shared cfg st cx l (HeapReplay.key valid) ↔
      UniqueGet.answerAt o str word = some (StringIndex.own str o (.string word)) := by
  constructor
  · rintro ⟨out,both,corrected⟩
    obtain ⟨d,seen⟩ := UniqueGet.required heap.layout rfl valid both.execution
    obtain ⟨v,yields⟩ := Inherited.select heap seen
    obtain ⟨z,modern⟩ := Inherited.total heap word
    have a := (Inherited.original heap valid rfl seen yields).mp both.execution
    have b := (Inherited.iff heap valid modern).mp corrected
    have eq := (StringGet.determined (a.symm.trans b)).2
    have agree := Inherited.recover heap.layout.bound seen
      ((StringGet.pick_iff.mpr yields).trans (by
        rw [eq];exact (StringGet.pick_iff.mpr modern).symm))
    exact agree ▸ seen
  intro seen
  obtain ⟨v,yields⟩ := Inherited.total heap word
  obtain ⟨out,both,eq⟩ := (Inherited.heap_path heap seen).witness valid
    (key:=HeapReplay.key valid) rfl (by rw [heap.layout.ready.found];rfl) yields cfg cx
  exact ⟨out,both,(Inherited.iff heap valid yields).mpr eq⟩

theorem Inherited.agreement (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (cfg : Input) (cx : E .t_execution_ctx) :
    Inherited.Shared cfg st cx l (HeapReplay.key valid) ↔
      (o.own (.string word) = none →
        word ≠ Restore.decimalUnits ∧
        ∀ i, i < str.length → word = ByteIndex.digits i → i < 2147483648) := by
  rw [Inherited.same_iff heap valid cfg cx,UniqueGet.answerAt,StringIndex.own]
  cases own : o.own (.string word) with
  | some desc => simp
  | none =>
    exact (IndexReport.agreement str word heap.layout.bound).trans
      ⟨fun h _ => h,fun h => h rfl⟩

theorem Inherited.lockstep (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (same : Inherited.Shared cfg st cx l (HeapReplay.key valid)) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) out) ↔
      StringGet.Call cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) out) := by
  obtain ⟨v,yields⟩ := Inherited.total heap word
  have seen := (Inherited.same_iff heap valid cfg cx).mp same
  rw [Inherited.original heap valid rfl seen yields,Inherited.iff heap valid yields]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.same_iff
#print axioms JsProof.JSCert.Source.Inherited.agreement
#print axioms JsProof.JSCert.Source.Inherited.lockstep
