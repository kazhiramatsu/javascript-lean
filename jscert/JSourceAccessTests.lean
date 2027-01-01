import JSourceAccessFrame
import JSourceRefTests

/-! Compare the expression result, the state change and the read back.
    Inputs here are independently constructed typed syntax trees. -/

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

def StringAccess.sample (i : Nat) (small : (ByteIndex.digits i).length ≤ 9007199254740991) :
    StringAccess :=
  ⟨StringRef.exampleAt i,small,_,.text [120] ⟨(StringReplay.valid_iff _).mp (by decide),by decide⟩⟩

theorem StringAccess.returned (project : Projects (Execution.Derives cfg)) :
    let p := StringAccess.sample 0 (by decide)
    let result := StringRef.exit p.job false false
    p.Run cfg false false result ∧ p.Old cfg false result ∧
    result.val = normalOut p.job.before.val (units [120]) ∧
    p.statement cfg false false p.lhs (F.out_ter_2 p.job.before (StringPut.item (.primitive (.text [97])))) ∧
    ¬ p.statement cfg false false p.lhs result := by
  intro p result
  obtain ⟨run,old,normal,read⟩ := p.ignored (i:=0) project rfl (by decide) (by decide)
  have support : p.support false = true := by decide +kernel
  have saved := p.both project support read p.lhs (.inl rfl)
  refine ⟨run,old,normal,saved.1,?_⟩
  intro wrong
  have seen := (p.statement_iff support read (p.targets project false false).1).mp wrong
  have eq := (StringGet.determined (normal.symm.trans seen)).2
  change Objects.Value.primitive (.text [120]) = .primitive (.text [97]) at eq
  contradiction

theorem StringAccess.error (project : Projects (Execution.Derives cfg))
    (call : Objects.Calls BoxedBrand.State) :
    let p := StringAccess.sample 0 (by decide)
    let final := StringRef.exit p.job true false
    p.Old cfg true final ∧ p.Run cfg true false final ∧
    final.val = done (TypeErrorBox.outHeap p.job.before 2) (result "throw" (Total.Heap.address 2)) ∧
    ∀ post : E .t_state, ∀ x : Objects.Value, final.val ≠ normalOut post.val (.val x) := by
  intro p final
  obtain ⟨run,prior,_⟩ := p.blocked (i:=0) project rfl (by decide) (by decide)
  exact ⟨prior,run,(p.strict_failure project call run).2⟩

theorem StringAccess.boundary (project : Projects (Execution.Derives cfg)) (mode : Bool) :
    let p := StringAccess.sample 2147483648 (by decide +kernel)
    let final := StringRef.exit p.job mode true
    (∀ out, ¬ p.Old cfg mode out) ∧ p.Run cfg mode true final ∧
    final.val = normalOut p.job.commit.val (units [120]) ∧
    p.statement cfg mode true p.lhs final ∧
    ∀ out, p.statement cfg mode true p.lhs out ↔ out = final := by
  intro p final
  obtain ⟨blocked,run,normal,read⟩ := p.signed_cut project mode rfl (by decide)
  have saved := p.both project rfl read p.lhs (.inl rfl)
  have eq : F.out_ter_2 (p.job.after true) (StringPut.item (.primitive p.job.value)) = final :=
    Subtype.ext ((PropertyRef.out_eq (p.job.layout true).state.clean
      (StringPut.value (.primitive p.job.value))).trans normal.symm)
  rw [eq] at saved
  exact ⟨blocked,run,normal,saved⟩

theorem StringAccess.no_undefined :
    ¬ StringAccess.Operand (some ([102,111,111],.undef)) := by
  intro supported
  obtain ⟨_,_,tree⟩ := supported _ _ rfl
  cases tree

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.returned
#print axioms JsProof.JSCert.Source.StringAccess.error
#print axioms JsProof.JSCert.Source.StringAccess.boundary
#print axioms JsProof.JSCert.Source.StringAccess.no_undefined
