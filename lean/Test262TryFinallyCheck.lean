import Test262TryFinallyBody

/-!
The first check inspects the function completion or the constructor of a thrown value. Subsequent checks inspect both counters after that one call. Resetting the counters preserves the common history across rows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryFinally
open JsProof.Values (Text)

inductive Claim where
  | same (value : Text) (thirdIsFunction : Bool)
  | throws
  deriving Lean.ToExpr

def Claim.check : Claim → Except Payload Payload → Bool
  | .same want _,.ok (.text got) => decide (got = want)
  | .throws,.error (.error _) => true
  | _,_ => false

inductive Claim.Holds : Claim → Except Payload Payload → Prop
  | same : Holds (.same msg extra) (.ok (.text msg))
  | thrown : Holds .throws (.error (.error msg))

theorem claim_iff {claim : Claim} {answer} :
    claim.check answer = true ↔ claim.Holds answer := by
  constructor
  · intro h
    cases claim with
    | same want extra =>
      cases answer with
      | error => cases h
      | ok v =>
        cases v with
        | text got =>
          have eq : got = want := of_decide_eq_true h
          rw [eq]
          exact .same
        | _ => cases h
    | throws =>
      cases answer with
      | ok => cases h
      | error v =>
        cases v with
        | error => exact .thrown
        | _ => cases h
  · intro h
    cases h with
    | same => rw [Claim.check,decide_eq_true_eq]
    | thrown => rfl

structure Row where
  body : Body
  claim : Claim
  catches : Nat
  finalizers : Nat
  deriving Lean.ToExpr

def reset (log : List Effect) : Store := {log}

def Row.Matches (r : Row) (log : List Effect) (t : Store) : Prop :=
  ∃ v, r.body.Called (reset log) v t ∧ r.claim.Holds v ∧
    t.catches = r.catches ∧ t.finalizers = r.finalizers

theorem Row.counts {r : Row} {log t} (ok : r.Matches log t) :
    r.catches = (if r.body.attempt.done.fault.isSome then 1 else 0) ∧
    r.finalizers = 1 ∧ t.log = (r.body.after (reset log)).log := by
  obtain ⟨_,ran,_,hc,hf⟩ := ok
  obtain ⟨_,c,f,_⟩ := effects ran
  obtain ⟨_,eq⟩ := TryFlow.Called.deterministic ran (r.body.progress _)
  rw [← hc,← hf,c,f,eq]
  exact ⟨Nat.zero_add _,rfl,rfl⟩

def Row.checked (r : Row) (log : List Effect) : Option Store := do
  let (v,t) ← r.body.invoke (reset log)
  guard (r.claim.check v && decide (t.catches = r.catches) && decide (t.finalizers = r.finalizers))
  pure t

theorem row_iff {r : Row} {log t} : r.checked log = some t ↔ r.Matches log t := by
  unfold Row.checked
  constructor
  · intro h
    obtain ⟨⟨v,w⟩,hit,h⟩ := GeneratorMeta.unpack h
    obtain ⟨_,valid,h⟩ := GeneratorMeta.unpack h
    cases h
    have checks : r.claim.check v && decide (t.catches = r.catches) &&
        decide (t.finalizers = r.finalizers) := by
      unfold guard at valid
      split at valid
      · assumption
      · cases valid
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at checks
    exact ⟨v,invoke_iff.mp hit,claim_iff.mp checks.1.1,checks.1.2,checks.2⟩
  · rintro ⟨v,hit,valid,hc,hf⟩
    refine GeneratorMeta.repack (invoke_iff.mpr hit) ?_
    dsimp only
    rw [claim_iff.mpr valid,hc,hf,decide_eq_true (rfl : r.catches = r.catches),
        decide_eq_true (rfl : r.finalizers = r.finalizers)]
    rfl

inductive Runs : List Row → List Effect → List Effect → Prop
  | nil : Runs [] xs xs
  | cons : Row.Matches r xs s → Runs rs s.log ys → Runs (r :: rs) xs ys

def rows : List Row → List Effect → Option (List Effect)
  | [],xs => some xs
  | r :: rs,xs => do
    let t ← r.checked xs
    rows rs t.log

theorem rows_iff {rs xs ys} : rows rs xs = some ys ↔ Runs rs xs ys := by
  constructor
  · induction rs generalizing xs with
    | nil => intro h;cases h;exact .nil
    | cons r rs ih =>
      rw [rows]
      intro h
      obtain ⟨s,one,more⟩ := GeneratorMeta.unpack h
      exact .cons (row_iff.mp one) (ih more)
  · intro h
    induction h with
    | nil => rfl
    | cons one _ ih =>
      rw [rows]
      exact GeneratorMeta.repack (row_iff.mpr one) ih

structure Program where
  first : Row
  rest : List Row
  deriving Lean.ToExpr

def check (p : Program) := (rows (p.first :: p.rest) []).isSome
def Observed (p : Program) := ∃ log, Runs (p.first :: p.rest) [] log

theorem check_iff : check p = true ↔ Observed p := by
  constructor
  · intro h
    unfold check at h
    cases e : rows (p.first :: p.rest) [] with
    | none => rw [e] at h;cases h
    | some log => exact ⟨_,rows_iff.mp e⟩
  · rintro ⟨_,h⟩
    rw [check,rows_iff.mpr h]
    rfl

end JsProof.Test262.TryFinally
