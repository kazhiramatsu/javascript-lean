import FlowClassSearchBind

/-! A successful check may contain any number of reads. It must leave
    the state intact for the next check, and a failing check must block. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear
variable {A S : Type} {s : S} {x y : Code S Unit} {p q : Bool}

def Confirms (s : S) (x : Code S Unit) (p : Bool) :=
  effect x s = if p then some ((),s) else none

def expectTrue (b : Bool) : Code S Unit := insist b (.done ())

theorem Confirms.test (s : S) (b : Bool) : Confirms s (expectTrue b) b := by
  cases b <;> rfl

theorem Confirms.conj (first : Confirms s x p) (second : Confirms s y q) :
    Confirms s (x.bind fun _ => y) (p && q) := by
  rw [Confirms,sequence,first]
  cases p
  · rfl
  · exact second

theorem Confirms.run {t} (proof : Confirms s x p) :
    Runs machine x s () t ↔ p = true ∧ t = s := by
  rw [runs_iff,proof]
  cases p
  · exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  constructor
  · intro hit
    cases hit
    exact ⟨rfl,rfl⟩
  · rintro ⟨_,rfl⟩
    rfl

theorem Confirms.thenDo (proof : Confirms s x p) (part : Code S A) :
    effect (x.bind fun _ => part) s = if p then effect part s else none := by
  rw [sequence,proof]
  cases p <;> rfl

theorem Confirms.again (proof : Confirms s x p) :
    effect x s = (if p then some s else none).map Commands.receipt := by
  rw [proof]
  cases p <;> rfl

end JsProof.Flow.Linear
