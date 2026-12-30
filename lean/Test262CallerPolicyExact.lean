import Test262CallerPolicyRun

/-!
Reading the inherited accessor and completing the enclosing Script are deterministic for either fixed policy. Only bare reads require an extension.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects
open FunctionAccess (Log)

theorem Answer.injective {a b : Answer} (h : a.completion = b.completion) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

theorem access_exact {pol : Policy} {p : Form} {start out a} :
    Access pol p start a out ↔ pol.answer p = a ∧ pol.tick start = out := by
  constructor
  · intro read
    obtain ⟨ans,h⟩ := Prod.mk.inj (Get.deterministic (access_step pol p start) read)
    exact ⟨Answer.injective ans,congrArg Heap.extra h⟩
  · rintro ⟨rfl,rfl⟩
    exact access_step ..

theorem truth_left {a : Answer} {v} (ans : a.completion = .normal v)
    (truth : Inspect v) : a = .disclosed ∨ a = .opaque := by
  cases a <;> cases ans
  · cases truth
  · exact .inl rfl
  · exact .inr rfl

theorem reads_iff {pol : Policy} {p : Form} {start result log} :
    Reads pol p start result log ↔ read pol p start = (result,log) := by
  constructor
  · intro steps
    unfold read
    cases steps with
    | first use =>
      obtain ⟨ans,rfl⟩ := access_exact.mp use
      rw [ans];rfl
    | @plain a _ _ g use val =>
      obtain ⟨ans,rfl⟩ := access_exact.mp use
      rw [ans]
      cases a <;> cases val
      · simp only [g];rfl
      · rfl
      · rfl
    | left _ use val truth =>
      obtain ⟨ans,rfl⟩ := access_exact.mp use
      rw [ans]
      rcases truth_left val truth with rfl | rfl <;> cases val <;> rfl
    | right g use _ again _ =>
      obtain ⟨ans,rfl⟩ := access_exact.mp use
      obtain ⟨_,rfl⟩ := access_exact.mp again
      rw [ans];simp only [g];rfl
  · intro eq
    have obs := observed pol p start
    rw [eq] at obs
    exact obs

theorem execution_iff {pol : Policy} {p : Form} {out} :
    Execution pol p out ↔ finishScript pol p = out := by
  constructor
  · rintro ⟨result,log,steps,rfl⟩
    rw [finishScript,reads_iff.mp steps]
  · rintro rfl;exact execution ..

def plainResult (p : Form) : Objects.Completion V :=
  if p.legacy then .typeError else .normal (.primitive .undef)

def activeResult : Form → V
  | .evaluate _ => .primitive .null
  | .wrapper v => if v.returned then .object 8 else .primitive .undef
  | _ => .primitive .undef

theorem standard_result (p : Form) :
    Execution .thrower p (.script (plainResult p)) := by
  rw [execution_iff,finishScript,thrower_first,deliver,plainResult]
  cases g : p.legacy <;> rfl

theorem checked_script {p : Form} (checked : p.guardOr = true) :
    Execution .active p (.script (.normal (.primitive .undef))) := by
  have g : p.legacy = false := by cases p <;> first | rfl | cases checked
  rw [execution_iff,finishScript,one_or_two checked,deliver,g];rfl

theorem active_result (p : Form) :
    Execution .active p (.script (.normal (activeResult p))) := by
  cases p with
  | inactive | evaluate => rw [execution_iff];rfl
  | wrapper v =>
    rw [execution_iff]
    unfold finishScript deliver activeResult discard
    cases v <;> first | rfl | rename_i c; cases c <;> rfl
  | _ => exact checked_script rfl

theorem difference (p : Form) :
    (∃ v, Execution .thrower p (.script (.normal v))) ↔ p.legacy = false := by
  have evt := execution_iff.mp (standard_result p)
  constructor
  · rintro ⟨v,obs⟩
    have h := evt.symm.trans (execution_iff.mp obs)
    unfold plainResult at h
    cases g : p.legacy with
    | false => rfl
    | true => rw [g] at h;cases h
  · intro g
    unfold plainResult at evt
    rw [g] at evt
    exact ⟨_,execution_iff.mpr evt⟩

end JsProof.Test262.CallerPolicy
