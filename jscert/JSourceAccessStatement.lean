import JSourceAccessMember

/-! Execute the following read as an expression statement. The
    reference is formed anew in the post-state of the assignment.
    Both spellings have the same possible outcomes. -/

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

variable {cfg : Input} {j : StringWrite} {mode enabled : Bool}
  {out : E .t_out} {l : T}

variable {x : Datum} {e : E .t_expr}

def StringAccess.statement (p : StringAccess) (cfg : Input) (mode enabled : Bool) (e : E .t_expr)
    (out : E .t_out) :=
  Execution.Derives cfg (.stat (p.job.after enabled) (p.environment mode) (F.stat_expr_1 e) out)

theorem StringAccess.query (p : StringAccess) (ok : p.support enabled = true)
    (seen : p.Reads cfg mode enabled x) (out : E .t_out) :
    let post := p.job.after enabled
    Execution.Derives cfg (.expr post (p.environment mode)
      (F.spec_object_get_2 p.job.ptr p.job.key) out) ↔
      out.val = normalOut post.val (.val (.primitive x)) := by
  intro post
  have heap := p.job.layout enabled
  have actual := (p.support_iff (cfg:=cfg) (p.environment mode)).mp ok
  obtain ⟨y,_,record⟩ := StringGet.all_results (p:=p.job.setup enabled)
    (StringReject.created p.job.valid p.job.size) heap p.job.name
    (fun _ => p.job.licensed) cfg (p.environment mode)
  have eq := (PropertyRef.get_iff (p.reference mode) (k:=p.job.key) heap.addressEq rfl
    heap.state.clean (StringPut.value (.primitive y))
    (fun result => (actual result).trans (record result))).mp seen.2.2
  have typed := PropertyRef.return_eq heap.state.clean (StringPut.value (.primitive x))
  have same : x = y := Objects.Value.primitive.inj
    (T.val.inj (pair_args (T.node.inj (typed.symm.trans eq)).2).2)
  rw [same]
  exact (actual out).trans (record out)

theorem StringAccess.statement_iff (p : StringAccess) (ok : p.support enabled = true)
    (seen : p.Reads cfg mode enabled x)
    (target : Local.Target cfg (p.job.after enabled) (p.environment mode) e.val
      (p.job.after enabled) (PropertyRef.raw (1 + 65536) p.job.word mode)) :
    p.statement cfg mode enabled e out ↔
      out.val = normalOut (p.job.after enabled).val (.val (.primitive x)) :=
  PropertyRef.read_statement (e:=e) (k:=p.job.key) target (p.job.layout enabled).addressEq rfl
    (p.job.layout enabled).state (p.job.layout enabled).state.clean
    (StringPut.value (.primitive x)) (p.query ok seen)

theorem StringAccess.both (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (ok : p.support enabled = true) (seen : p.Reads cfg mode enabled x) :
    let post := p.job.after enabled
    let result := F.out_ter_2 post (StringPut.item (.primitive x))
    ∀ e, e = p.lhs ∨ e = p.member →
      p.statement cfg mode enabled e result ∧
      ∀ out, p.statement cfg mode enabled e out ↔ out = result := by
  intro post result e kind
  have target : Local.Target cfg post (p.environment mode) e.val post
      (PropertyRef.raw (1 + 65536) p.job.word mode) := by
    rcases kind with rfl | rfl
    · exact (p.targets project mode enabled).1
    · exact (p.targets project mode enabled).2
  have value : result.val = normalOut post.val (.val (.primitive x)) :=
    PropertyRef.out_eq (p.job.layout enabled).state.clean (StringPut.value (.primitive x))
  refine ⟨(p.statement_iff ok seen target).mpr value,?_⟩
  intro out
  rw [p.statement_iff ok seen target,← value]
  exact ⟨Subtype.ext,fun eq => eq ▸ rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.query
#print axioms JsProof.JSCert.Source.StringAccess.statement_iff
#print axioms JsProof.JSCert.Source.StringAccess.both
