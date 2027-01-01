import JSourceNamedAssign

/-! Invert any assignment through a named receiver. A missing
    property still requires a successful earlier own-property
    lookup. This detects the signed cutoff before an edit. -/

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

theorem Named.Box.required (h : Named.Box p st name c o)
    (project : Projects (Execution.Derives cfg))
    {lhs : E .t_expr} (left : Local.Target cfg st (Global.entry mode) lhs.val st
      (PropertyRef.raw 65537 p.job.word mode))
    (run : Execution.Derives cfg (.expr st (Global.entry mode)
      (F.expr_assign_3 lhs F.None_0 p.rhs) out)) :
    ∃ d, UniqueGet.answerAt o p.job.text p.job.word = some d := by
  have target : Local.Target cfg st (Global.entry mode) lhs.val st (StringRef.slot p.job mode).val := by
    rw [StringRef.target]; exact left
  have assigned := (ObjectRef.source (lhs:=lhs) (rhs:=p.rhs) (a:=StringRef.slot p.job mode)
    (v:=StringRef.rhs p.job) target (h.value project mode)).mp run
  obtain ⟨_,write,_⟩ := (ObjectRef.split h.root.table.state (StringRef.clean p.job mode)
    (StringRef.valid p.job)).mp assigned
  have put := (ObjectRef.put (addr:=p.job.ptr) (key:=p.job.key) (StringRef.target p.job mode)
    rfl rfl (StringDefine.mode_eq mode) (StringRef.valid p.job)).mp write
  obtain ⟨_,_,⟨_,_,probe,_⟩,_⟩ := (PutAttempt.dispatch h.root.table.state h.layout.ready.pointer
    (text_clean _) h.methods (StringRef.valid p.job) (StringDefine.clean mode)).mp put
  obtain ⟨d,seen,_⟩ := UniqueGet.forced h.layout p.job.name probe
    (node_eq r832 (both_ok h.layout.ready.pointer (text_clean _)))
  exact ⟨d,seen⟩

theorem Named.Box.assignment_iff (h : Named.Box p st name c o)
    (project : Projects (Execution.Derives cfg))
    (missing : Objects.StringIndex.own p.job.text o (.string p.job.word) = none)
    {lhs : E .t_expr} (left : Local.Target cfg st (Global.entry mode) lhs.val st
      (PropertyRef.raw 65537 p.job.word mode)) :
    (∃ out, Execution.Derives cfg (.expr st (Global.entry mode)
      (F.expr_assign_3 lhs F.None_0 p.rhs) out)) ↔ p.job.word ≠ Restore.decimalUnits := by
  constructor
  · rintro ⟨_,run⟩ boundary
    obtain ⟨_,possible⟩ := h.required project left run
    rw [Objects.StringIndex.own] at missing
    rw [UniqueGet.answerAt] at possible
    cases entry : o.own (.string p.job.word) with
    | some d => rw [entry] at missing; contradiction
    | none =>
      rw [entry] at possible
      cases ((IndexReport.excluded _ _).mpr boundary).symm.trans possible
  · exact fun ok => ⟨_,h.assign project ⟨missing,ok⟩ left⟩

theorem Named.Box.follow_iff (h : Named.Box p st name c o)
    (project : Projects (Execution.Derives cfg))
    (missing : Objects.StringIndex.own p.job.text o (.string p.job.word) = none) (mode : Bool) :
    h.Follows cfg mode ↔ p.job.word ≠ Restore.decimalUnits :=
  ⟨fun yes => (h.assignment_iff (lhs:=Named.index h.root.text.1 p.job.name) project missing
    (h.root.indexed project ⟨p.job.name,p.bound⟩ mode)).mp ⟨_,yes.2.2.1⟩,
    fun ok => h.follow project ⟨missing,ok⟩ mode⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.Box.required
#print axioms JsProof.JSCert.Source.Named.Box.assignment_iff
#print axioms JsProof.JSCert.Source.Named.Box.follow_iff
