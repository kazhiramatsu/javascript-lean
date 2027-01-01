import JSourceOwnCompare

/-! Controls against the old boundary counterexample and the pinned
    Test262 object search. All large witnesses remain symbolic. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

open Typed.Total.Heap
variable {l : E .t_object_loc} {o : Object} {c m : T} {out : Getter}

theorem StringOwn.lexical (key : E .t_string)
    (mem : key.val ∈ [[45,48],[48,48],[49,46,48],[43,49],[48,120,49],[49,95,48],
      [32,49],ByteIndex.digits 4294967295,ByteIndex.digits 4294967296].map units) :
    StringOwn.index key = none := by
  obtain ⟨name,inside,eq⟩ := List.mem_map.mp mem
  rw [StringOwn.scanner eq.symm]
  exact (show ∀ n ∈ [[45,48],[48,48],[49,46,48],[43,49],[48,120,49],[49,95,48],
    [32,49],ByteIndex.digits 4294967295,ByteIndex.digits 4294967296],
    StringIndex.index (.string n) = none by decide +kernel) _ inside

theorem StringOwn.boundary (cfg : Input) (cx : E .t_execution_ctx) :
    Typed.Derives cfg (.spec sampleHeap cx (F.spec_object_get_own_prop_2 sampleLocation boundaryKey)
      (F.ret_2 sampleHeap wrongCharacter)) ∧
    (∀ out : Getter, ¬ Execution.Derives cfg
      (.spec sampleHeap cx (F.spec_object_get_own_prop_2 sampleLocation boundaryKey) out)) ∧
    (∃ out : Getter, StringOwn.Derives cfg sampleHeap cx sampleLocation boundaryKey out ∧
      out.val = getter sampleHeap.val) ∧
    JsProof.Test262.StringExotic.read (heap [97,98]) (.string decimalUnits) =
      some (.primitive .undef) := by
  obtain ⟨reference,_,_,missing,actual,blocked⟩ := Forced.separation cfg cx
  refine ⟨reference,blocked,?_,actual⟩
  have made : Created [97,98] := created (by decide)
  have eq : sampleHeap = ByteIndex.state [97,98] made.valid := Subtype.ext Forced.sample_state
  rw [eq]
  exact (StringOwn.total (StringOwn.fresh made) (NumberInput.valid 2147483648) cfg cx none).mpr
    missing

theorem StringOwn.hit {p : Setup} {i : Nat} (made : Created p.text)
    (inside : i < p.text.length) (apart : ByteIndex.Unwritten p i)
    (cfg : Input) (cx : E .t_execution_ctx) :
    (∃ out, StringOwn.Derives cfg (ByteIndex.state p.text made.valid) cx
      (ByteIndex.location p.text made.valid) (HeapReplay.key (NumberInput.valid i)) out ∧
      out.val = answer (ByteIndex.store p.text) (.attr (StringIndex.data p.text[i]))) ∧
    JsProof.Test262.StringExotic.read p.after (Assign.indexKey i) =
      some (.primitive (.text [p.text[i]])) := by
  have small := Nat.lt_of_lt_of_le inside made.size
  obtain ⟨modern,out,run,reply⟩ := StringOwn.indexed made small apart cfg cx
  rw [indexUnit _ small inside] at reply
  refine ⟨⟨out,run,reply⟩,?_⟩
  rw [modern.actual,ByteIndex.element,dite_eq_left inside]

theorem StringOwn.upper {p : Setup} {i : Nat} (made : Created p.text)
    (inside : i < p.text.length) (large : 2147483648 < i) (apart : ByteIndex.Unwritten p i)
    (cfg : Input) (cx : E .t_execution_ctx) :
    IndexReport.Missed p i p.text[i] ∧
    ∃ out, StringOwn.Derives cfg (ByteIndex.state p.text made.valid) cx
      (ByteIndex.location p.text made.valid) (HeapReplay.key (NumberInput.valid i)) out ∧
      out.val = answer (ByteIndex.store p.text) (.attr (StringIndex.data p.text[i])) ∧
      ¬ Execution.Derives cfg (Forced.ask p.text (ByteIndex.digits i) made.valid
        (NumberInput.valid i) cx out) := by
  obtain ⟨mismatch,_,_,excluded⟩ := Forced.missed cfg cx made inside large apart
  obtain ⟨out,run,reply⟩ := (StringOwn.hit made inside apart cfg cx).1
  exact ⟨mismatch,out,run,reply,fun old => excluded ⟨out,old,reply⟩⟩

theorem StringOwn.reject_long (tooLong : Arrays.maxLength < str.length)
    {key : E .t_string}
    (contents : slot (getObj st.val l.val) "object_prim_value_" = present (units str)) :
    ¬ StringOwn.Derives cfg st cx l key out :=
  fun h => Nat.not_le_of_gt tooLong (StringOwn.supported h contents).2

theorem StringOwn.after_put (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word)
    (d : Descriptor) (cfg : Input) (cx : E .t_execution_ctx) :
    StringOwn.Shared cfg (layout.ready.put valid d) cx l (HeapReplay.key valid) := by
  have updated : StringOwn.Layout (layout.ready.put valid d) l (o.put (.string word) d) c m str :=
    ⟨layout.ready.afterPut valid d,layout.method,layout.contents,layout.text,layout.bound⟩
  exact StringOwn.table updated valid (Object.own_put _ _ _) cfg cx

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringOwn.lexical
#print axioms JsProof.JSCert.Source.StringOwn.boundary
#print axioms JsProof.JSCert.Source.StringOwn.hit
#print axioms JsProof.JSCert.Source.StringOwn.upper
#print axioms JsProof.JSCert.Source.StringOwn.reject_long
#print axioms JsProof.JSCert.Source.StringOwn.after_put
