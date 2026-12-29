import Test262DynamicActiveRead
import Test262DynamicActiveWith
import Test262DynamicActiveRequest

/-!
The compulsory script step creates the actual batch of host requests. It shares the function-creation and strict directive semantics of the dormant reader. The two assert.sameValue expressions in the object environment of a promise return undefined. Every other admitted wrapper preserves the value of the import expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicActive
def Form.finish (form : Form) (env : DynamicDormant.Env) : Option DynamicDormant.Result :=
  match form with
  | .withRequest .. => none
  | _ => env.completion

def Form.completion (form : Form) (id : Nat) : Option DynamicDormant.Result :=
  match form with
  | .withRequest .. => none
  | _ => some (.promise id)

structure Snapshot where
  declarations : DynamicDormant.Env
  batch : Batch
  comparisons : List Comparison
  result : Option DynamicDormant.Result

def Program.script (p : Program) (strict : Bool) : Option Snapshot := do
  guard (p.form.enabled strict)
  let code := DynamicDormant.prelude strict p.duplicate ++ [.evaluate (.evaluation p.expr)]
  let (env,batch) ← DynamicDormant.execute ordinary (DynamicDormant.initial strict) {} code
  let comparisons ← p.form.tests
  guard (comparisons.all Comparison.correct)
  return ⟨env,batch,comparisons,p.form.finish env⟩

def Program.snapshot (p : Program) (strict : Bool) : Snapshot :=
  let id := (schedule p.expr {}).1
  let env := {DynamicDormant.environment strict p.duplicate with
    completion := some (.promise id),entered := [.evaluation p.expr]}
  ⟨env,(schedule p.expr {}).2,p.form.expected,p.form.completion id⟩

def Program.allowed (p : Program) (strict : Bool) :=
  p.form.enabled strict && p.form.correct

theorem alwaysChecked (f : Form) : f.expected.all Comparison.correct = true := by
  cases f <;> rfl

theorem once (p : Program) (strict : Bool) :
    DynamicDormant.execute ordinary (DynamicDormant.initial strict) {}
      (DynamicDormant.prelude strict p.duplicate ++ [.evaluate (.evaluation p.expr)]) =
      some ((p.snapshot strict).declarations,(p.snapshot strict).batch) := by
  rw [DynamicDormant.direct,ordinary,scheduled]
  rfl

theorem finished (p : Program) (strict : Bool) (ok : p.allowed strict = true) :
    p.script strict = some (p.snapshot strict) := by
  rw [Program.allowed,Bool.and_eq_true] at ok
  unfold Program.script
  refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
  · rw [ok.1]; rfl
  refine Objects.Assign.bind_some_iff.mpr ⟨_,once p strict,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨_,with_ok p.form ok.2,?_⟩
  refine Objects.Assign.bind_some_iff.mpr ⟨(),?_,?_⟩
  · rw [alwaysChecked]; rfl
  obtain ⟨duplicate,form,expr⟩ := p
  cases form <;> rfl

theorem allowed_sloppy {p : Program} (h : p.allowed true = true) (strict : Bool) :
    p.allowed strict = true := by
  rw [Program.allowed,Bool.and_eq_true] at h ⊢
  exact ⟨sloppy_allowed h.1 strict,h.2⟩

structure Entered (strict : Bool) (source : String) (p : Program) : Prop where
  sourceText : Read.Reads strict source p
  control : Enters strict p.form
  grammar : ∀ t ∈ p.expr.tails, Negative.Imports.Permitted strict t.site
  execution : p.script strict = some (p.snapshot strict)
  enteredOnce : (p.snapshot strict).declarations.entered = [.evaluation p.expr]
  assertions : ∀ c ∈ (p.snapshot strict).comparisons, c.actual = c.expected
  result : (p.snapshot strict).result = p.form.completion (schedule p.expr {}).1
  issued : (p.snapshot strict).batch.requests.map Request.name = names p.expr
  count : (p.snapshot strict).batch.tasks.fresh = p.expr.depth

theorem entered {source p} (strict : Bool) (h : Read.decode source = some p)
    (ok : p.allowed strict = true) : Entered strict source p := by
  have done := finished p strict ok
  rw [Program.allowed,Bool.and_eq_true] at ok
  refine ⟨Read.decoded strict h,(enabled_iff _ _).mp ok.1,p.expr.permitted strict,done,rfl,
    with_pass p.form ok.2,rfl,scheduled_names p.expr {},?_⟩
  exact (fresh p.expr {}).1.trans (Nat.zero_add _)

end JsProof.Test262.DynamicActive
