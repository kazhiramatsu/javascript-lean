import JSourceAccessOutcomes
import JSiteDataAccessQuery

/-! At the AST level a member name elaborates to access by a string
    literal. No lexical claim about printing arbitrary names follows. -/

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

open Typed.Invariant.Script.Global

def StringAccess.member (p : StringAccess) := F.expr_member_2 F.expr_this_0 p.job.key

theorem StringAccess.live (p : StringAccess) (mode enabled : Bool) :
    Typed.Invariant.Context (p.job.after enabled).val (p.environment mode).val := by
  let heap := p.job.layout enabled
  rw [StringAccess.environment,StringRef.binding]
  have chain : Chain (p.job.after enabled).val rootLex := by
    refine ⟨initial_chain.list,initial_chain.unique,initial_chain.last,?_⟩
    rw [heap.contents]
    exact initial_chain.live
  refine .mk mode chain chain ⟨[],rfl⟩ (.object ?_)
  have found := heap.layout.ready.found
  rw [heap.addressEq] at found
  refine ⟨_,_,_,found,?_⟩
  have valid := heap.layout.ready.valid
  simpa only [record,T.ok,List.all_cons,List.all_nil,Bool.and_true,Bool.true_and,
    Bool.and_eq_true] using valid

theorem StringAccess.targets (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (mode enabled : Bool) :
    let post := p.job.after enabled
    let r := PropertyRef.raw (1 + 65536) p.job.word mode
    Local.Target cfg post (p.environment mode) p.lhs.val post r ∧
    Local.Target cfg post (p.environment mode) p.member.val post r := by
  have state := (p.job.layout enabled).state
  have context := p.live mode enabled
  have receiver := StringRef.receiver p.job mode
  have strict := StringRef.strict p.job mode
  exact ⟨PropertyRef.this_target (k:=p.job.key) project state context receiver strict rfl
      ⟨p.job.name,p.bound⟩,
    PropertyRef.this_member (k:=p.job.key) project state context receiver strict rfl
      ⟨p.job.name,p.bound⟩⟩

theorem StringAccess.notation (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (mode enabled : Bool) (out : E .t_out) :
    (StringRef.Expression p.job cfg p.job.before (p.environment mode) p.member p.rhs mode enabled out ↔
      p.Run cfg mode enabled out) ∧
    (Execution.Derives cfg (.expr p.job.before (p.environment mode)
      (F.expr_assign_3 p.member F.None_0 p.rhs) out) ↔ p.Old cfg mode out) := by
  have left : Local.Target cfg p.job.before (p.environment mode) p.member.val p.job.before
      (StringRef.slot p.job mode).val := by
    rw [StringRef.target]
    exact (p.targets project mode false).2
  have right := p.evaluate project mode
  exact ⟨(StringRef.expression (lhs:=p.member) (rhs:=p.rhs) left right).trans
      (p.run_iff project).symm,
    (StringRef.historical_source (lhs:=p.member) (rhs:=p.rhs) left right).trans
      (p.old_iff project).symm⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.live
#print axioms JsProof.JSCert.Source.StringAccess.targets
#print axioms JsProof.JSCert.Source.StringAccess.notation
