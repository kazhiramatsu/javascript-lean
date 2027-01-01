import JSourceAccessProof

/-! Use the same frame for the assignment and all subsequent source
    observations. The additional operand check requires a representable
    key and an ES5 literal for the right side. -/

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

variable {cx : E .t_execution_ctx} {helpers : Bool} {program : StringExotic.Program}
  {post : E .t_state} {addr : E .t_object_loc} {k : Text} {x : Datum}
  {a : StringExotic.Setup}

def StringAccess.Rebuilt (f : StringAdd.Frame cfg cx mode a post addr)
    (write : a.write = some (k,x)) :=
  StringRef.Writes f write ∧
  ∃ p : StringAccess, p.job = StringWrite.job f write ∧ p.Installed cfg mode post

def StringAccess.Compared (cfg : Input) (cx : E .t_execution_ctx) (mode helpers : Bool)
    (program : StringExotic.Program) : Prop :=
  StringAdd.Verified cfg cx mode helpers program ∧
  ∃ post addr, ∃ f : StringAdd.Frame cfg cx mode program.setup post addr,
    (∀ k x, ∀ write : program.setup.write = some (k,x), StringAccess.Rebuilt f write) ∧
    ∀ (i : Nat) a, program.tests[i]? = some a → StringGet.Certified cfg post cx addr program.setup a

theorem StringAccess.compared (project : Projects (Execution.Derives cfg)) :
    StringAccess.Compared cfg cx mode helpers program ↔
      StringRef.Compared cfg cx mode helpers program ∧ StringAccess.Operand program.setup.write := by
  constructor
  · rintro ⟨verified,post,addr,f,assignments,reads⟩
    refine ⟨⟨verified,post,addr,f,fun k x write => (assignments k x write).1,reads⟩,?_⟩
    intro k x write
    obtain ⟨p,job,_⟩ := (assignments k x write).2
    have bound := p.bound
    have lit := p.literal
    rw [job] at bound lit
    exact ⟨bound,_,lit⟩
  · rintro ⟨⟨verified,post,addr,f,assignments,reads⟩,operand⟩
    refine ⟨verified,post,addr,f,?_,reads⟩
    intro k x write
    obtain ⟨bound,tree,literal⟩ := operand k x write
    exact ⟨assignments k x write,⟨StringWrite.job f write,bound,tree,literal⟩,rfl,
      StringAccess.installed project f write bound literal⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.compared
