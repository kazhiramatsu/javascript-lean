import Test262NumericSpacesRow

/-!
The loop proof includes all counter values. The policy is universally quantified, including bases where an implementation can approximate a parsed integer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericSpaces
open JsProof.Values
open NumericPrefix (Policy Probe Expected Call)

inductive Program where
  | units (op : Op) (us labels : List Text) (tail : Text)
  | separator (op : Op) (u tail : Text)
  | radix (s : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def sep (op : Op) (u t : Text) : NumericPrefix.Program :=
  ⟨op,[⟨call op (u ++ t),.number .nan⟩,
       ⟨call op (triple u ++ t),.number .nan⟩,⟨call op u,.number .nan⟩]⟩

def base (s : Text) (i : Nat) : Probe :=
  ⟨⟨.integer,.text s,some (.number (.ofNat i))⟩,.number .nan⟩

theorem base_iff (s : Text) (i : Nat) :
    (base s i).check NumericPrefix.reject = true ↔
      ∀ p, (base s i).actual.Effect p .nan := by
  constructor
  · intro h p
    obtain ⟨n,a,b⟩ := Probe.every (Probe.checked.mp h) p
    change Number.nan = n at b
    exact b.symm ▸ a
  · intro h
    exact Probe.checked.mpr ⟨.nan,h NumericPrefix.reject,rfl⟩

def approved : Program → Bool
  | .units op us labels t =>
    decide (0 < us.length ∧ us.length ≤ 65536 ∧ labels.length = us.length) &&
      checks (row op us t) 0 us.length
  | .separator op u t => NumericPrefix.checked NumericPrefix.reject (sep op u t)
  | .radix s => checks (fun i => (base s i).check NumericPrefix.reject) 2 35

/-- Var n receives NaN for parseFloat. The corresponding let n is fresh
for each parseInt iteration. All successful paths end with undefined. -/
structure Exit where
  result : Datum
  counter : Option Nat
  globalN : Option Number
  deriving Repr,DecidableEq,Lean.ToExpr

def finish : Program → Exit
  | .units op us _ _ => ⟨.undef,some us.length,match op with
      | .floating => some .nan
      | .integer => none⟩
  | .separator .. => ⟨.undef,none,none⟩
  | .radix .. => ⟨.undef,some 37,none⟩

inductive Executes : Program → Exit → Prop where
  | units (n : 0 < us.length ∧ us.length ≤ 65536 ∧ labels.length = us.length)
      (run : Steps (Row op us t) us.length 0) :
      Executes (.units op us labels t) (finish (.units op us labels t))
  | separator (run : ∀ p, NumericPrefix.Effects p (sep op u t)) :
      Executes (.separator op u t) (finish (.separator op u t))
  | radix (run : Steps (fun i => ∀ p, (base s i).actual.Effect p .nan) 37 2) :
      Executes (.radix s) (finish (.radix s))

theorem unit_sequence {us : List Text} (small : us.length ≤ 65536) :
    checks (row op us t) 0 us.length = true ↔ Steps (Row op us t) us.length 0 := by
  have inst := sequence (row op us t) (Row op us t) 0 us.length
    (by rw [Nat.zero_add]; exact Nat.le_trans small (by decide)) (row_iff op us t)
  rw [Nat.zero_add] at inst
  exact inst

theorem radix_sequence (s : Text) :
    approved (.radix s) = true ↔ Steps (fun i => ∀ p, (base s i).actual.Effect p .nan) 37 2 :=
  sequence _ _ 2 35 (by decide) (base_iff s)

theorem executes_iff : Executes a out ↔ approved a = true ∧ out = finish a := by
  constructor
  · intro ok
    cases ok with
    | units n run =>
      rw [approved,Bool.and_eq_true,decide_eq_true_eq,unit_sequence n.2.1]
      exact ⟨⟨n,run⟩,rfl⟩
    | separator run => exact ⟨NumericPrefix.universal_iff.mpr run,rfl⟩
    | radix run => exact ⟨(radix_sequence _).mpr run,rfl⟩
  · rintro ⟨ok,rfl⟩
    cases a with
    | units op us ls t =>
      rw [approved,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .units ok.1 ((unit_sequence ok.1.2.1).mp ok.2)
    | separator => exact .separator (NumericPrefix.universal_iff.mp ok)
    | radix => exact .radix ((radix_sequence _).mp ok)

theorem all_radices (ok : Executes (.radix s) out) (lo : 2 ≤ i) (hi : i ≤ 36) (p : Policy) :
    (base s i).actual.eval p = some .nan ∧ out = ⟨.undef,some 37,none⟩ := by
  cases ok with
  | radix run => exact ⟨Call.eval_iff.mpr (run.bounds.2 i lo (Nat.lt_succ_of_le hi) p),rfl⟩

end JsProof.Test262.NumericSpaces
