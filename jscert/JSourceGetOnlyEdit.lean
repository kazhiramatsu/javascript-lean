import JSourceGetOnlyCriterion

/-! Updates here are the low-level JSCert heap relations. They make
    no assertion about whether an arbitrary source assignment or
    delete expression can obtain permission to perform the edit. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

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

theorem UniqueGet.after_write
    (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
    (valid : Text.Valid word) (v : Objects.Value) (w e f : Bool)
    (cfg : Input) (cx : E .t_execution_ctx) :
    let desc := Descriptor.data v w e f
    UniqueGet.Exact cfg (layout.ready.put valid desc) cx l word (some desc) v := by
  intro desc
  have updated : StringOwn.Layout (layout.ready.put valid desc) l
      (o.put (.string word) desc) c (StringReplay.methods str) str :=
    ⟨layout.ready.afterPut valid desc,layout.method,layout.contents,layout.text,layout.bound⟩
  apply UniqueGet.read updated valid (by intro h; cases h) _ UniqueGet.Yields.data
  rw [UniqueGet.answerAt,Object.own_put]

theorem UniqueGet.after_remove
    (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
    (valid : Text.Valid word) (last : o.prototype = none)
    (cfg : Input) (cx : E .t_execution_ctx) :
    (∃ result : E .t_out, Execution.Derives cfg (.expr (layout.ready.erase valid) cx
      (F.spec_object_get_2 l (HeapReplay.key valid)) result)) ↔ word ≠ Restore.decimalUnits := by
  have updated : StringOwn.Layout (layout.ready.erase valid) l
      (o.erase (.string word)) c (StringReplay.methods str) str :=
    ⟨layout.ready.afterErase valid,layout.method,layout.contents,layout.text,layout.bound⟩
  have data : UniqueGet.DataAt (o.erase (.string word)) word := by
    intro desc seen
    rw [Object.own_erase] at seen
    cases seen
  rw [UniqueGet.exists_iff updated (key:=HeapReplay.key valid) rfl valid last data,
    Object.own_erase]
  exact ⟨fun h => h rfl,fun h _ => h⟩

/-- At 2^31 the first lookup has no derivation. A table write returns
    exactly its own value. Removing that entry restores the failure,
    even when there is a prototype. Both edits determine their states. -/
theorem UniqueGet.edit_cycle
    (layout : StringOwn.Layout st l o c (StringReplay.methods str) str)
    (miss : o.own (.string Restore.decimalUnits) = none)
    (v : Objects.Value) (cfg : Input) (cx : E .t_execution_ctx) :
    let valid : Text.Valid Restore.decimalUnits := NumberInput.valid 2147483648
    let desc := Descriptor.fresh v
    let key := HeapReplay.key valid
    let request := F.spec_object_get_2 l key
    let written := layout.ready.put valid desc
    let erased := (layout.ready.afterPut valid desc).erase valid
    (∀ out, ¬ Execution.Derives cfg (.expr st cx request out)) ∧
    (∀ post, holds (F.object_set_property_5 st l key (HeapReplay.attribute desc) post) ↔
      post = written) ∧
    UniqueGet.Exact cfg written cx l Restore.decimalUnits (some desc) v ∧
    (∀ post, holds (F.object_rem_property_4 written l key post) ↔ post = erased) ∧
    (∀ out, ¬ Execution.Derives cfg (.expr erased cx request out)) := by
  intro valid desc key request written erased
  refine ⟨fun _ => UniqueGet.blocked layout (key:=key) rfl miss,layout.ready.set_iff valid desc,
    UniqueGet.after_write layout valid v true true true cfg cx,
    (layout.ready.afterPut valid desc).remove_iff valid,?_⟩
  have final : StringOwn.Layout erased l
      ((o.put (.string Restore.decimalUnits) desc).erase (.string Restore.decimalUnits)) c
      (StringReplay.methods str) str :=
    ⟨(layout.ready.afterPut valid desc).afterErase valid,
      layout.method,layout.contents,layout.text,layout.bound⟩
  exact fun _ => UniqueGet.blocked final (key:=key) rfl (Object.own_erase _ _)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.UniqueGet.after_write
#print axioms JsProof.JSCert.Source.UniqueGet.after_remove
#print axioms JsProof.JSCert.Source.UniqueGet.edit_cycle
