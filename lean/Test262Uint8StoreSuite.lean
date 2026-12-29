import Test262Uint8StoreCommit

/-!
Method-independent Script observations for byte codec clients. Assertions on thrown errors distinguish the optional retained prefix from the report of a successful operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Store
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Move JsProof.Objects.DataViews
open JsProof.Objects.Uint8Text

inductive Claim where
  | fresh (expected : List Nat)
  | thrown (snapshot : Option (List Nat))
  | result (counts : Report) (expected : List Nat) (backing : Option (List Nat))
  | text (expected : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Claim.helper : Claim → Bool
  | .fresh _ | .thrown (some _) | .result .. => true
  | _ => false

def Claim.assertions : Claim → Nat
  | .fresh _ => 4
  | .thrown none | .text _ => 1
  | .thrown (some _) => 2
  | .result _ _ none => 3
  | .result _ _ (some _) => 4

def Claim.check : Claim → Output → Bool
  | .fresh expect, .fresh actual => decide (actual = expect)
  | .thrown none, .syntax _ => true
  | .thrown (some image), .syntax (some b) => decide (b.view = image)
  | .result counts view none, .stored b got => decide (got = counts ∧ b.view = view)
  | .result counts view (some all), .stored b got =>
    decide (got = counts ∧ b.view = view ∧ b.bytes = all)
  | .text s, .string value => decide (value = s)
  | _,_ => false

inductive Observed : Claim → Output → Prop where
  | array {bytes : List Nat} : Observed (.fresh bytes) (.fresh bytes)
  | failed : Observed (.thrown none) (.syntax b)
  | prefixWritten {b : Target} : Observed (.thrown (some b.view)) (.syntax (some b))
  | into {b : Target} : Observed (.result counts b.view none) (.stored b counts)
  | alias {b : Target} : Observed (.result counts b.view (some b.bytes)) (.stored b counts)
  | string : Observed (.text s) (.string s)

theorem observed_iff (c : Claim) (v : Output) : c.check v = true ↔ Observed c v := by
  constructor
  · intro hit
    cases c with
    | fresh =>
      cases v <;> try cases hit
      · cases of_decide_eq_true hit
        exact .array
    | text =>
      cases v <;> try cases hit
      · cases of_decide_eq_true hit
        exact .string
    | thrown snap =>
      cases v with
      | «syntax» target =>
        cases snap with
        | none => exact .failed
        | some =>
          cases target with
          | none => cases hit
          | some => cases of_decide_eq_true hit; exact .prefixWritten
      | _ => cases snap <;> cases hit
    | result counts view witness =>
      cases v with
      | stored target got =>
        cases witness with
        | none =>
          obtain ⟨rfl,rfl⟩ := of_decide_eq_true hit
          exact .into
        | some =>
          obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true hit
          exact .alias
      | _ => cases witness <;> cases hit
  · intro ok
    cases ok <;> simp only [Claim.check,decide_eq_true_eq,and_self]

structure Probe (A : Type) where
  input : A
  claim : Claim
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Suite (A : Type) := List (Probe A)

def helper (p : Suite A) := p.any (fun a => a.claim.helper)

def nChecks (p : Suite A) :=
  p.foldl (fun n a => n + a.claim.assertions) 0

def passed (run : A → Option Output) (p : Suite A) :=
  p.all fun q => match run q.input with
    | some out => q.claim.check out
    | none => false

inductive Executed (op : A → Output → Prop) : Suite A → Prop where
  | nil : Executed op []
  | cons : op x out → Observed c out → Executed op rest → Executed op (⟨x,c⟩::rest)

theorem passed_iff {run : A → Option Output} {op : A → Output → Prop}
    (exactRun : ∀ {x out}, run x = some out ↔ op x out) (p : Suite A) :
    passed run p = true ↔ Executed op p := by
  induction p with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons q qs ih =>
    obtain ⟨x,c⟩ := q
    change ((match run x with
      | some out => c.check out
      | none => false) && passed run qs) = true ↔ _
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨first,tail⟩
      cases e : run x with
      | none => rw [e] at first; cases first
      | some out => rw [e] at first; exact .cons (exactRun.mp e) ((observed_iff _ _).mp first) tail
    · intro ok
      cases ok with
      | cons head yes tail => rw [exactRun.mpr head]; exact ⟨(observed_iff _ _).mpr yes,tail⟩

theorem Executed.each (done : Executed op p) (mem : q ∈ p) :
    ∃ out, op q.input out ∧ Observed q.claim out := by
  induction done with
  | nil => cases mem
  | cons step seen _ ih =>
    cases mem with
    | head => exact ⟨_,step,seen⟩
    | tail _ later => exact ih later

end JsProof.Test262.Uint8Store
