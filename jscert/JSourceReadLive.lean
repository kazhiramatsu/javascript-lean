import JSourceGetOnlyCriterion
import JPreservationAllocation

/-! The wrapper and primitive data properties are live on the initial
    heap. Replacing the newly allocated record at its own location
    preserves the concrete allocation and heap invariant. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

structure StringGet.Safe (o : Object) : Prop where
  unique : o.Unique
  parent : o.prototype = some 70
  fields : ∀ k d, o.own k = some d →
    ∃ x w e f, d = Descriptor.data (.primitive x) w e f

theorem StringGet.Safe.put (safe : StringGet.Safe o)
    (k : Objects.Key) (x : Datum) (w e f : Bool) :
    StringGet.Safe (o.put k (.data (.primitive x) w e f)) := by
  refine ⟨safe.unique.put _ _,?_,?_⟩
  · exact safe.parent
  · intro q desc here
    by_cases eq : q = k
    · subst q
      rw [Object.own_put] at here
      exact ⟨_,_,_,_,(Option.some.inj here).symm⟩
    rw [Object.own_put_other _ eq] at here
    exact safe.fields _ _ here

theorem StringGet.base (str : Text) : StringGet.Safe (StringIndex.base (some 70) str) := by
  rw [← StringBox.base]
  have bare : StringGet.Safe StringBox.table := ⟨List.nodup_nil,rfl,by intro _ _ h; cases h⟩
  exact bare.put _ _ false false false

theorem StringGet.Safe.live (safe : StringGet.Safe o) : LiveObject initial o := by
  refine ⟨safe.unique,?_,?_⟩
  · intro j seen
    cases Option.some.inj (safe.parent.symm.trans seen)
    exact initial_state.builtin (by decide)
  · intro k desc here
    obtain ⟨_,_,_,_,rfl⟩ := safe.fields k desc here
    trivial

def StringGet.cell (o : Object) (str : Text) :=
  record o sampleClass.val (StringReplay.methods str)

theorem StringGet.Safe.fresh (safe : StringGet.Safe o) (str : Text) :
    Fresh initial (StringGet.cell o str) := by
  have clean : (StringReplay.methods str).ok = true := by
    simp [StringReplay.methods,methodEntry,ByteIndex.slotEntry,ls,pair,atom,present,units,T.ok]
  refine ⟨⟨o,sampleClass.val,StringReplay.methods str,rfl,by simp [sampleClass,units,T.ok],clean⟩,
    ?_,?_,?_,⟨[83,116,114,105,110,103],rfl⟩,?_,.inl rfl⟩
  · simp [StringGet.cell,record,sampleClass,units,StringReplay.methods,ls,pair,atom,
      methodEntry,ByteIndex.slotEntry,present,Linked,LinkedAll,LiveValue,safe.live]
  · change [atom "object_get_own_prop_",atom "object_prim_value_"].Nodup
    simp [atom]
  · intro p mem
    change p ∈ [methodEntry,ByteIndex.slotEntry str] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> exact Nat.lt_succ_self 1
  · refine .inr ⟨70,?_,initial_ends (by decide)⟩
    change (o.prototype.map loc).getD nullV = loc 70
    rw [safe.parent]
    rfl

theorem StringGet.Safe.insert (safe : StringGet.Safe o) (str : Text) :
    StateOK (insertObject initial 1 (StringGet.cell o str)) :=
  initial_state.insert_object allocation_start (safe.fresh str)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.Safe.put
#print axioms JsProof.JSCert.Source.StringGet.base
#print axioms JsProof.JSCert.Source.StringGet.Safe.live
#print axioms JsProof.JSCert.Source.StringGet.Safe.fresh
#print axioms JsProof.JSCert.Source.StringGet.Safe.insert
