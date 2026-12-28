import Test262ThrowValueCase

/-!
A complete Script can interleave var initializations and checked catches. The final statement is always a tested throw. An empty or declaration-only input cannot certify a property vacuously.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThrowValue
open JsProof.Values (Datum)
open GeneratorMeta (unpack repack)

inductive Instruction where
  | define (k : Name) (value : Expr)
  | attempt (trial : Trial)
  deriving Lean.ToExpr

inductive Program where
  | last (trial : Trial)
  | more (first : Instruction) (rest : Program)
  deriving Lean.ToExpr

def step (s : Store) : Instruction → Option Store
  | .define k e => do pure (s.set k (← eval s e))
  | .attempt t => t.accept s

inductive Step : Store → Instruction → Store → Prop
  | define : Evaluated s e v → Step s (.define k e) (s.set k v)
  | attempt : Caught t s u → Step s (.attempt t) u

theorem step_iff : step s i = some u ↔ Step s i u := by
  constructor
  · intro h
    cases i with
    | define k e =>
      rw [step] at h
      obtain ⟨v,hit,h⟩ := unpack h
      cases h
      exact .define (evaluated hit)
    | attempt => exact .attempt (trial_iff.mp h)
  · intro h
    cases h with
    | define h => rw [step];exact repack h.known rfl
    | attempt h => exact trial_iff.mpr h

def run : Program → Store → Option Store
  | .last t,s => t.accept s
  | .more head rest,s => do run rest (← step s head)

inductive Runs : Program → Store → Store → Prop
  | last : Caught t s u → Runs (.last t) s u
  | more : Step s head u → Runs rest u w → Runs (.more head rest) s w

theorem run_iff : run p s = some u ↔ Runs p s u := by
  induction p generalizing s with
  | last =>
    constructor
    · exact fun h => .last (trial_iff.mp h)
    · intro h;cases h with | last ok => exact trial_iff.mpr ok
  | more head rest ih =>
    constructor
    · intro h
      rw [run] at h
      obtain ⟨_,first,tail⟩ := unpack h
      exact .more (step_iff.mp first) (ih.mp tail)
    · intro h
      cases h with
      | more first tail =>
        rw [run]
        exact repack (step_iff.mpr first) (ih.mpr tail)

def check (p : Program) := (run p {}).isSome
def Observed (p : Program) := ∃ s, Runs p {} s

theorem check_iff : check p = true ↔ Observed p := by
  constructor
  · intro h
    unfold check at h
    cases eq : run p {} with
    | none => rw [eq] at h;cases h
    | some s => exact ⟨s,run_iff.mp eq⟩
  · rintro ⟨s,h⟩
    rw [check,run_iff.mpr h]
    rfl

theorem Runs.final_caught (ran : Runs p s u) : ∃ t w, Caught t w u := by
  induction ran with
  | last h => exact ⟨_,_,h⟩
  | more _ _ ih => exact ih

theorem Runs.unique (a : Runs p s u) (b : Runs p s w) : u = w :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Test262.ThrowValue
