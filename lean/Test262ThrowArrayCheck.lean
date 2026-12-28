import Test262ThrowArrayCatch

/-!
The checker exposes two distinct initialized arrays, at least one completed throw trial and an exact count of successful comparisons. Initialization and all subsequent trials share a single state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowArray
open GeneratorMeta (unpack repack)
open ConcatScripts (initial)

def trials (n : Names) : List Trial → State → Option State
  | [],s => some s
  | r :: rs,s => do
    let u ← r.run n s
    trials n rs u

inductive Executed (n : Names) : List Trial → State → State → Prop
  | nil : Executed n [] s s
  | cons : Trial.Proved r n s u → Executed n rs u t → Executed n (r :: rs) s t

theorem trials_iff {n rs s t} : trials n rs s = some t ↔ Executed n rs s t := by
  constructor
  · induction rs generalizing s with
    | nil => intro ok;cases ok;exact .nil
    | cons r rs ih =>
      rw [trials]
      intro ok
      obtain ⟨_,one,more⟩ := unpack ok
      exact .cons (trial_iff.mp one) (ih more)
  · intro ok
    induction ok with
    | nil => rfl
    | cons one _ ih => rw [trials];exact repack (trial_iff.mpr one) ih

def comparisons : List Trial → Nat
  | [] => 0
  | r :: rs => width (r.first :: r.rest) + comparisons rs

theorem Executed.count {n rs s t} (ok : Executed n rs s t) :
    t.probes = s.probes + comparisons rs := by
  induction ok with
  | nil => rfl
  | cons one _ ih =>
    obtain ⟨_,_,_,traced⟩ := one
    rw [ih,traced.exact,Nat.add_assoc,comparisons]

theorem Executed.progress {n r rs s t} (ok : Executed n (r :: rs) s t) :
    s.probes < t.probes := by
  cases ok with
  | cons one more =>
    obtain ⟨_,_,_,traced⟩ := one
    rw [more.count]
    exact Nat.lt_of_lt_of_le traced.progress (Nat.le_add_right _ _)

structure Program where
  left : Triple
  right : Triple
  first : Trial
  rest : List Trial
  deriving Lean.ToExpr

def run (p : Program) : Option State := do
  let (a,h) ← setup p.left initial
  let (b,t) ← setup p.right h
  guard (a ≠ b)
  trials ⟨a,b⟩ (p.first :: p.rest) ⟨t,0,0⟩

def check (p : Program) := (run p).isSome

def Observed (p : Program) : Prop :=
  ∃ a h b t out, Built p.left initial a h ∧ Built p.right h b t ∧ a ≠ b ∧
    Executed ⟨a,b⟩ (p.first :: p.rest) ⟨t,0,0⟩ out ∧
    0 < out.probes ∧ out.probes = comparisons (p.first :: p.rest)

theorem check_iff : check p = true ↔ Observed p := by
  constructor
  · intro ok
    unfold check at ok
    cases eq : run p with
    | none => rw [eq] at ok;cases ok
    | some out =>
      obtain ⟨⟨a,h⟩,one,eq⟩ := unpack eq
      obtain ⟨⟨b,t⟩,two,eq⟩ := unpack eq
      obtain ⟨_,good,eq⟩ := unpack eq
      have steps := trials_iff.mp eq
      unfold guard at good
      split at good
      · exact ⟨a,h,b,t,out,setup_iff.mp one,setup_iff.mp two,by assumption,steps,
                steps.progress,steps.count.trans (Nat.zero_add _)⟩
      · cases good
  · rintro ⟨a,h,b,t,out,one,two,ne,steps,_⟩
    have ran : run p = some out := by
      refine repack (setup_iff.mpr one) (repack (setup_iff.mpr two)
        (repack (x := ()) ?_ (trials_iff.mpr steps)))
      unfold guard;rw [ite_eq_left ne];rfl
    rw [check,ran];rfl

end JsProof.Test262.ThrowArray
