import Test262BufferBuildCheck

/-!
Each closed statement group observes its own fresh receiver and either one caught
exception or local reads. No surviving aliases are read across groups.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBuild
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build


abbrev Program := List Case

def executeAll (host : Host) : Program → Option (List (Step Fresh))
  | [] => some []
  | c :: rest =>
    match execute host c with
    | none => none
    | some t => (executeAll host rest).map (t :: ·)

inductive Checked (host : Host) : Program → List (Step Fresh) → Prop where
  | nil : Checked host [] []
  | next : Executed host c out → Checked host cs os → Checked host (c :: cs) (out :: os)

theorem executeAll_iff : executeAll host cs = some os ↔ Checked host cs os := by
  constructor
  · intro yes
    induction cs generalizing os with
    | nil => cases yes;exact .nil
    | cons c cs ih =>
      rw [executeAll] at yes
      cases head : execute host c with
      | none => rw [head] at yes;cases yes
      | some t =>
        rw [head] at yes
        cases tail : executeAll host cs with
        | none => rw [tail] at yes;cases yes
        | some rest =>
          rw [tail] at yes
          cases yes
          exact .next (execute_iff.mp head) (ih tail)
  · intro done
    induction done with
    | nil => rfl
    | next first _ ih => rw [executeAll,execute_iff.mpr first,ih];rfl

theorem Checked.count {host cs os} (done : Checked host cs os) : os.length = cs.length := by
  induction done with
  | nil => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

theorem Checked.each {host cs os} (done : Checked host cs os) :
    ∀ c ∈ cs, ∃ out ∈ os, Created host c.request out ∧ verifies c.test out = true := by
  induction done with
  | nil => intro c no;cases no
  | next step _ ih =>
    intro c mem
    cases mem with
    | head => exact ⟨_,.head _,step⟩
    | tail _ member =>
      obtain ⟨t,seen,yes⟩ := ih c member
      exact ⟨t,.tail _ seen,yes⟩

def run (_strict : Bool) := executeAll bounded
def Runs (_strict : Bool) := Checked bounded

theorem run_iff {strict p out} : run strict p = some out ↔ Runs strict p out :=
  executeAll_iff

end JsProof.Test262.BufferBuild
