import Test262LabelBreakStep
import Test262GeneratorMetaEval

/-!
The assignment result fills the break's empty slot. Its label retains the number. The final if then supplies undefined precisely when the strict comparison passes. Error 2 is an opaque fresh failure token, never exposed on success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LabelBreak
open GeneratorMeta (num unpack repack V truth flag strict)
open Objects.ForIn (start)
open TryFlow (condition withLabel)

abbrev Outcome := TryFlow.Outcome State V

def execute (p : Program) := withLabel "lbl"
  (loop (body p) [key₁,key₂] .undef) [] (before p)

theorem exactly_one {p : Program} (small : p.offset + p.left ≤ 2^53) :
    TryForIn.Visit (world p) (body p) (start 0) .undef (before p)
      ⟨[key₁],.stop (some "lbl") (some (num (p.offset+p.left))),after p⟩ ∧
    execute p = some (.normal (some (num (p.offset+p.left))),after p) :=
  ⟨first (walk p) (first_break small),labelled (walk p) (first_break small) []⟩

def passes (p : Program) (s : State) := strict (num s.result) (num p.expected)

def verify (p : Program) : TryFlow.Action State V :=
  condition .undef truth (fun s => some (.ok (flag (!passes p s)),s))
    (TryFlow.raise (.object 2)) TryFlow.empty

def scriptRun (p : Program) : Option Outcome := do
  let (r,t) ← execute p
  match r with
  | .normal _ => verify p t
  | x => pure (x,t)

theorem script_iff {p : Program} (small : p.offset + p.left ≤ 2^53) :
    scriptRun p = some (.normal (some .undef),after p) ↔ passes p (after p) = true := by
  rw [scriptRun,(exactly_one small).2]
  change verify p (after p) = _ ↔ _
  unfold verify
  cases eq : passes p (after p) with
  | true =>
    exact ⟨fun _ => rfl,fun _ =>
      TryFlow.no_else (x := flag false) (by rw [eq];rfl) rfl⟩
  | false =>
    constructor
    · intro h
      have other : condition .undef truth (fun s => some (.ok (flag (!passes p s)),s))
          (TryFlow.raise (.object 2)) TryFlow.empty (after p) =
          some (.thrown (.object 2),after p) :=
        TryFlow.condition_iff.mpr (.left (x := flag true) (t := after p)
          (result := (.thrown (.object 2),after p)) (by rw [eq];rfl) rfl rfl)
      cases (Option.some.inj (other.symm.trans h))
    · intro h;cases h

def check (p : Program) : Bool :=
  valid (p.offset+p.left) && (valid p.expected &&
    decide (scriptRun p = some (.normal (some .undef),after p)))

def Observed (p : Program) : Prop :=
  p.offset + p.left ≤ 2^53 ∧ p.expected ≤ 2^53 ∧
    Objects.Get ForInOrder.inert (world p) 0 (.string key₁) (.object 0) 2
      (.normal (num p.left),world p) ∧
    TryForIn.Visit (world p) (body p) (start 0) .undef (before p)
      ⟨[key₁],.stop (some "lbl") (some (num (p.offset+p.left))),after p⟩ ∧
    execute p = some (.normal (some (num (p.offset+p.left))),after p) ∧
    passes p (after p) = true ∧ scriptRun p = some (.normal (some .undef),after p)

theorem check_iff {p} : check p = true ↔ Observed p := by
  unfold check valid
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨small,expected,ran⟩
    have one := exactly_one small
    exact ⟨small,expected,read_left p,one.1,one.2,(script_iff small).mp ran,ran⟩
  · rintro ⟨small,expected,_,_,_,_,ran⟩
    exact ⟨small,expected,ran⟩

end JsProof.Test262.LabelBreak
