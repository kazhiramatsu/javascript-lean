import JSourceNamedPut

/-! A named left-hand side, evaluation of the right literal,
    PutValue, the actual return value and a second resolution of
    the identifier in the post-state. -/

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

theorem Named.Box.value (h : Named.Box p st name c o)
    (project : Projects (Execution.Derives cfg)) (mode : Bool) :
    Local.Evaluation cfg st (Global.entry mode) p.rhs.val st (StringRef.rhs p.job).val := by
  rw [p.right_code,StringRef.rhs,StringPut.value]
  exact Local.evaluated h.root.table.state (h.root.context mode) project (.literal p.literal)

theorem Named.Box.assign (h : Named.Box p st name c o)
    (project : Projects (Execution.Derives cfg)) (free : Named.Free p o)
    {lhs : E .t_expr} (left : Local.Target cfg st (Global.entry mode) lhs.val st
      (PropertyRef.raw 65537 p.job.word mode)) :
    Execution.Derives cfg (.expr st (Global.entry mode) (F.expr_assign_3 lhs F.None_0 p.rhs)
      (F.out_ter_2 h.next (StringRef.rhs p.job))) := by
  have target : Local.Target cfg st (Global.entry mode) lhs.val st (StringRef.slot p.job mode).val := by
    rw [StringRef.target]; exact left
  apply (ObjectRef.source (lhs:=lhs) (rhs:=p.rhs) (a:=StringRef.slot p.job mode)
    (v:=StringRef.rhs p.job) target (h.value project mode)).mpr
  apply (ObjectRef.split h.root.table.state (StringRef.clean p.job mode)
    (StringRef.valid p.job)).mpr
  have ready := (h.changed project).root.table.state
  refine ⟨F.out_void_1 h.next,?_,(ObjectRef.complete ready (StringRef.valid p.job)
    (void_result ready)).mpr rfl⟩
  exact (ObjectRef.put (addr:=p.job.ptr) (key:=p.job.key) (StringRef.target p.job mode)
    rfl rfl (StringDefine.mode_eq mode) (StringRef.valid p.job)).mpr (h.put free cfg _ mode)

def Named.Box.Follows (h : Named.Box p st name c o) (cfg : Input) (mode : Bool) :=
  let result := F.out_ter_2 h.next (StringRef.rhs p.job)
  let context := Global.entry mode
  let member := Named.member h.root.text.1 p.job.name
  let indexed := Named.index h.root.text.1 p.job.name
  let read := F.stat_expr_1 indexed
  result.val = normalOut h.next.val (.val (.primitive p.job.value)) ∧
  Execution.Derives cfg (.expr st context (F.expr_assign_3 member F.None_0 p.rhs) result) ∧
  Execution.Derives cfg (.expr st context (F.expr_assign_3 indexed F.None_0 p.rhs) result) ∧
  Execution.Derives cfg (.stat h.next context read result) ∧
  (∀ out, Execution.Derives cfg (.stat h.next context read out) ↔ out = result)

theorem Named.Box.follow (h : Named.Box p st name c o)
    (project : Projects (Execution.Derives cfg)) (free : Named.Free p o) (mode : Bool) :
    h.Follows cfg mode := by
  have good : Text.Representable p.job.word := ⟨p.job.name,p.bound⟩
  exact ⟨PropertyRef.out_eq (h.changed project).root.table.state.clean (StringPut.value _),
    h.assign project free (h.root.dotted project good mode),
    h.assign project free (h.root.indexed project good mode),h.readback project mode⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.Box.value
#print axioms JsProof.JSCert.Source.Named.Box.assign
#print axioms JsProof.JSCert.Source.Named.Box.follow
