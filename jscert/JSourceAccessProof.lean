import JSourceAccessStatement
import JSourceRefFrame

/-! Transfer a successful Test262 setup write to the expression using
    the same receiver in its this binding. Local names and their
    declaration steps are outside this change of context. -/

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

variable {cx : E .t_execution_ctx} {a : StringExotic.Setup}
  {post : E .t_state} {addr : E .t_object_loc} {word : Text} {x : Datum}

def StringAccess.Operand (w : Option (Text × Datum)) :=
  ∀ k x, w = some (k,x) →
    k.length ≤ 9007199254740991 ∧ ∃ literal, Window.Literal literal (.val (.primitive x))

theorem StringAccess.empty : StringAccess.Operand none := fun _ _ eq => nomatch eq

theorem StringAccess.numeric {n : Values.Number} (small : word.length ≤ 9007199254740991) :
    StringAccess.Operand (some (word,.number n)) := by
  rintro k x eq
  cases eq
  exact ⟨small,_,.number n⟩

def StringAccess.Installed (p : StringAccess) (cfg : Input) (mode : Bool)
    (post : E .t_state) : Prop :=
  let value := normalOut post.val (.val (.primitive p.job.value))
  (∀ enabled out, p.Run cfg mode enabled out ↔ enabled = true ∧ out.val = value) ∧
  (∀ out, p.Old cfg mode out ↔ p.job.word ≠ Restore.decimalUnits ∧ out.val = value) ∧
  (∀ out, Execution.Derives cfg (.expr p.job.before (p.environment mode)
      (F.expr_assign_3 p.member F.None_0 p.rhs) out) ↔
      p.job.word ≠ Restore.decimalUnits ∧ out.val = value) ∧
  (∀ enabled out, StringRef.Expression p.job cfg p.job.before (p.environment mode)
    p.member p.rhs mode enabled out ↔ enabled = true ∧ out.val = value) ∧
  p.Run cfg mode true (StringRef.exit p.job mode true) ∧ p.job.commit = post ∧
  p.Reads cfg mode true p.job.value ∧
  ∀ e, e = p.lhs ∨ e = p.member →
    p.statement cfg mode true e (F.out_ter_2 post (StringPut.item (.primitive p.job.value))) ∧
      ∀ out, p.statement cfg mode true e out ↔ out.val = value

theorem StringAccess.installed (project : Projects (Execution.Derives cfg))
    (f : StringAdd.Frame cfg cx mode a post addr) (write : a.write = some (word,x))
    (bound : word.length ≤ 9007199254740991) {tree : T}
    (literal : Window.Literal tree (.val (.primitive x))) :
    let job := StringWrite.job f write
    let p : StringAccess := ⟨job,bound,tree,literal⟩
    p.Installed cfg mode post := by
  intro job p
  obtain ⟨_,_,run,historical,_⟩ := StringRef.writes f write
  have commit : p.job.commit = post := (StringWrite.begin_write f write).2.1
  have revised : ∀ enabled out, p.Run cfg mode enabled out ↔
      enabled = true ∧ out.val = normalOut post.val (.val (.primitive p.job.value)) := by
    intro enabled out
    rw [p.run_iff project]
    exact (StringRef.run_iff _ (cx:=cx) (entry:=p.job.before)).symm.trans
      (run p.job.before enabled out)
  have prior : ∀ out, p.Old cfg mode out ↔ p.job.word ≠ Restore.decimalUnits ∧
      out.val = normalOut post.val (.val (.primitive p.job.value)) := by
    intro out
    rw [p.old_iff project]
    exact (StringRef.historical _ (cx:=cx) (entry:=p.job.before)).symm.trans
      (historical p.job.before out)
  have normal := StringRef.normal_value p.job (mode:=mode) (enabled:=true) (.inl rfl)
  change (StringRef.exit p.job mode true).val =
    normalOut p.job.commit.val (.val (.primitive p.job.value)) at normal
  rw [commit] at normal
  have saved := (revised true _).mpr ⟨rfl,normal⟩
  have read := (p.fresh project saved).2
  refine ⟨revised,prior,fun out => (p.notation project mode true out).2.trans (prior out),
    fun enabled out => (p.notation project mode enabled out).1.trans (revised enabled out),
    saved,commit,read,?_⟩
  intro e form
  obtain ⟨existsRun,only⟩ := p.both project rfl read e form
  have value := PropertyRef.out_eq (p.job.layout true).state.clean
    (StringPut.value (.primitive p.job.value))
  change p.statement cfg mode true e
    (F.out_ter_2 p.job.commit (StringPut.item (.primitive p.job.value))) at existsRun
  rw [commit] at existsRun
  refine ⟨existsRun,?_⟩
  intro out
  rw [only,←commit]
  exact ⟨fun eq => eq.symm ▸ value,fun eq => Subtype.ext (eq.trans value.symm)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.empty
#print axioms JsProof.JSCert.Source.StringAccess.numeric
#print axioms JsProof.JSCert.Source.StringAccess.installed
