import JSourceInheritedContinue

/-! Total execution of Get on the certified wrapper heap, including
      inherited objects. All observations characterize a rule derivation. -/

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

def Inherited.descriptor (o : Object) (str word : Text) :=
  Inherited.lookup word (StringIndex.own str o (.string word))

theorem Inherited.result (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (yields : UniqueGet.Yields (Inherited.descriptor o str word) v)
    (run : StringGet.Derives cfg st cx l (HeapReplay.key valid) out) :
    out.val = normalOut st.val (.val v) := by
  obtain ⟨_,own,property,first,middle,last⟩ := run
  have got := StringOwn.result heap.layout valid first
  have resolved := Inherited.resolved (d:=StringIndex.own str o (.string word))
    heap valid (r:=property) (cfg:=cfg) (cx:=cx) ⟨_,middle,by
      change op {} "spec_object_get_prop_2" [l.val,units word,own.val] = _
      rw [got]
      exact node_eq r837 (three_ok heap.layout.ready.pointer (text_clean _)
        (UniqueGet.ready heap.state.clean _))⟩
  apply UniqueGet.finish (x:=l.val) heap.state.clean yields last
  change op {} "spec_object_get_2" [op {} "value_object" [l.val],property.val] = _
  have value : op {} "value_object" [l.val] = l.val := by
    rw [ptr_node heap.layout.ready.pointer,heap.addressEq]
    rfl
  rw [resolved,value]
  exact node_eq r830 (both_ok heap.layout.ready.pointer (UniqueGet.ready heap.state.clean _))

theorem Inherited.iff (heap : StringGet.Heap st l o str) (valid : Text.Valid word)
    (yields : UniqueGet.Yields (Inherited.descriptor o str word) v) :
    StringGet.Call cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) out) ↔
      out.val = normalOut st.val (.val v) := by
  rw [StringGet.call_iff heap (word:=word) rfl]
  refine ⟨Inherited.result heap valid yields,fun eq => ?_⟩
  have same : out = StringGet.done st v :=
    Subtype.ext (eq.trans (StringGet.completed heap v).symm)
  exact same.symm ▸ Inherited.returns heap valid yields cfg cx

theorem Inherited.total (heap : StringGet.Heap st l o str) (word : Text) :
    ∃ v, UniqueGet.Yields (Inherited.descriptor o str word) v := by
  apply Inherited.default_value
  obtain ⟨x,yields⟩ := heap.safe.primitive heap.layout.bound word
  exact ⟨_,yields⟩

def Inherited.run (_heap : StringGet.Heap st l o str) (valid : Text.Valid word) :
    Option (E .t_out) :=
  (StringGet.pick (Inherited.lookup word (StringGet.scan o str valid))).map (StringGet.done st)

theorem Inherited.run_iff (heap : StringGet.Heap st l o str) (valid : Text.Valid word) :
    Inherited.run heap valid = some out ↔
      StringGet.Call cfg (.expr st cx (F.spec_object_get_2 l (HeapReplay.key valid)) out) := by
  obtain ⟨v,yields⟩ := Inherited.total heap word
  rw [Inherited.iff heap valid yields, Inherited.run, StringGet.scan_eq, ← StringGet.completed heap]
  unfold Inherited.descriptor at yields
  rw [StringGet.pick_iff.mpr yields, Option.map_some, Option.some.injEq]
  exact ⟨fun eq => eq ▸ rfl,fun eq => (Subtype.ext eq).symm⟩

theorem Inherited.observes (heap : StringGet.Heap st l o str) (valid : Text.Valid word) :
    StringGet.Observes cfg st cx l word v ↔
      UniqueGet.Yields (Inherited.descriptor o str word) v := by
  constructor
  · rintro ⟨good,out,run,answer⟩
    obtain ⟨_,yields⟩ := Inherited.total heap word
    have got := (Inherited.iff heap good yields).mp run
    exact (StringGet.determined (got.symm.trans answer)).2 ▸ yields
  intro yields
  exact ⟨valid,_,(Inherited.iff heap valid yields).mpr
    (StringGet.completed heap _),StringGet.completed heap _⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.result
#print axioms JsProof.JSCert.Source.Inherited.iff
#print axioms JsProof.JSCert.Source.Inherited.total
#print axioms JsProof.JSCert.Source.Inherited.run_iff
#print axioms JsProof.JSCert.Source.Inherited.observes
