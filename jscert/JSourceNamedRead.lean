import JSourceNamedBox

/-! Resolve the variable in the current store, then read a present
    own data property. No assumption on the result of GetValue is
    needed. The read can also follow a write to the box itself. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

variable {p : StringAccess} {o : Objects.Object} {out : E .t_out}
  {cx : E .t_execution_ctx}
open Typed.Invariant.Script.Global hiding Key

theorem Named.Box.get (h : Named.Box p st name c o)
    {conf : Bool} (found : o.own (.string p.job.word) = some (.data v w e conf)) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 p.job.ptr p.job.key) out) ↔
      out.val = normalOut st.val (.val v) := by
  have hit : UniqueGet.answerAt o p.job.text p.job.word = some (some (.data v w e conf)) := by
    rw [UniqueGet.answerAt,found]
  exact (UniqueGet.read (d:=some (.data v w e conf)) h.layout p.job.name (fun h => nomatch h) hit .data cfg cx).iff rfl

theorem Named.Box.observe (h : Named.Box p st name c o)
    (project : Projects (Execution.Derives cfg))
    {conf : Bool} (found : o.own (.string p.job.word) = some (.data v w e conf)) :
    Execution.Derives cfg (.stat st (Global.entry mode)
      (F.stat_expr_1 (Named.index h.root.text.1 p.job.name)) out) ↔
      out.val = normalOut st.val (.val v) :=
  PropertyRef.read_statement (e:=Named.index h.root.text.1 p.job.name) (k:=p.job.key)
    (l:=p.job.ptr) (h.root.indexed project ⟨p.job.name,p.bound⟩ mode) rfl rfl
    h.root.table.state h.root.table.state.clean (StringPut.value v) (fun _ => h.get found)

theorem Named.Box.readback (h : Named.Box p st name c o)
    (project : Projects (Execution.Derives cfg)) (mode : Bool) :
    let result := F.out_ter_2 h.next (StringRef.rhs p.job)
    let statement := F.stat_expr_1 (Named.index h.root.text.1 p.job.name)
    Execution.Derives cfg (.stat h.next (Global.entry mode) statement result) ∧
    ∀ out, Execution.Derives cfg (.stat h.next (Global.entry mode) statement out) ↔
      out = result := by
  intro result statement
  have after := h.changed project
  have found : (Named.written p o).own (.string p.job.word) =
      some (.data (.primitive p.job.value) true true true) := o.own_put _ _
  have exactRead (o : E .t_out) :
      Execution.Derives cfg (.stat h.next (Global.entry mode) statement o) ↔ o = result := by
    have returned : result.val = normalOut h.next.val (.val (.primitive p.job.value)) :=
      PropertyRef.out_eq after.root.table.state.clean (StringPut.value _)
    rw [show Execution.Derives cfg (.stat h.next (Global.entry mode) statement o) ↔
      o.val = normalOut h.next.val (.val (.primitive p.job.value)) from after.observe project found,
      ←returned]
    exact ⟨Subtype.ext,fun eq => eq ▸ rfl⟩
  exact ⟨(exactRead _).mpr rfl,exactRead⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.Box.get
#print axioms JsProof.JSCert.Source.Named.Box.observe
#print axioms JsProof.JSCert.Source.Named.Box.readback
