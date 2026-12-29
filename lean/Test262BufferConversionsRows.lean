import Test262BufferConversionsBox

/-!
A checked table row distinguishes negative zero, round-trippable formatted padding, ToIndex and ToClampedIndex. Invalid string numerals become NaN. Unsupported conversions have no witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

inductive Family where
  | transfer | slice
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Atom where
  | decimal (neg : Bool) (integer : Nat) (digit : Option Nat := none)
  | infinity (neg : Bool)
  | nan
  | flag (value : Bool)
  | nil
  | text (contents : String)
  deriving Repr, DecidableEq, Lean.ToExpr

def safe (c : Char) : Bool :=
  decide (32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c.toNat ≠ 34 ∧ c.toNat ≠ 92)

def Atom.read : Atom → Option Datum
  | .decimal neg n none => (Decimal.ofParts neg n 0).map Datum.number
  | .decimal neg n (some d) =>
    if d < 10 then (Decimal.ofParts neg (10*n+d) (-1)).map Datum.number else none
  | .infinity neg => some (.number (if neg then .negInfinity else .posInfinity))
  | .nan => some (.number .nan)
  | .flag b => some (.flag b)
  | .nil => some .null
  | .text s =>
    if (bytes s).all safe && decide ((bytes s).length ≤ 64)
      then some (.text (GeneratorMeta.ascii s)) else none

theorem safe_text {s : String} (ok : Atom.read (.text s) = some d) :
    ∀ c ∈ bytes s, 32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c.toNat ≠ 34 ∧ c.toNat ≠ 92 := by
  rw [Atom.read] at ok
  split at ok
  · rename_i secure
    intro c mem
    exact of_decide_eq_true ((checked_all safe _).mp ((Bool.and_eq_true _ _).mp secure).1 c mem)
  · cases ok

structure Row where
  raw : Atom
  expected : Int
  deriving Repr, DecidableEq, Lean.ToExpr

def spaces : Text := [9,11,12,0xfeff,0x3000,10,13,0x2028,0x2029]

def surround (t : Text) := spaces ++ t ++ spaces

def spellNumber (n : Number) : Option Text :=
  if n.sameValue .negZero then some [45,48] else NumberText.render n

def padding : Datum → Option (Option Text)
  | .text s => some (some (surround s))
  | .number n => (spellNumber n).map (fun s => some (surround s))
  | _ => some none

theorem padded_negative_zero : padding (.number .negZero) = some (some (surround [45,48])) := by rfl

def offset (i : Int) : Nat := if 0 ≤ i then i.toNat else 32 - i.natAbs

def valid (f : Family) (i : Int) (n : Number) : Bool :=
  match f with
  | .transfer =>
    decide (0 ≤ i ∧ i ≤ 255 ∧ (DataViews.toIndex n).toOption = some i.toNat)
  | .slice =>
    decide (-32 ≤ i ∧ i ≤ 32 ∧ ArrayEdit.relative 32 (ArraySearch.truncate n) = offset i)

structure Resolved where
  raw : Datum
  value : Number
  padded : Option Text
  deriving Repr, DecidableEq, Lean.ToExpr

def same (x : Number) : Option Text → Bool
  | none => true
  | some s => decide (NumericText.toNumber s = some x)

def resolve (f : Family) (r : Row) : Option Resolved :=
  match r.raw.read with
  | some d =>
    match codec.asNumber (.primitive d) with
    | some (.normal n) =>
      match padding d with
      | some padded =>
        if valid f r.expected n && same n padded then some ⟨d,n,padded⟩ else none
      | none => none
    | _ => none
  | none => none

structure ResolvedBy (f : Family) (r : Row) (a : Resolved) : Prop where
  literal : r.raw.read = some a.raw
  numeric : codec.asNumber (.primitive a.raw) = some (.normal a.value)
  pad : padding a.raw = some a.padded
  expected : valid f r.expected a.value = true
  exact : same a.value a.padded = true

theorem resolve_iff : resolve f r = some a ↔ ResolvedBy f r a := by
  constructor
  · intro ok
    rw [resolve] at ok
    split at ok
    next d lit =>
      split at ok
      next n num =>
        split at ok
        next p pad =>
          split at ok
          next both =>
            cases ok
            obtain ⟨eq,kept⟩ := (Bool.and_eq_true _ _).mp both
            exact ⟨lit,num,pad,eq,kept⟩
          · cases ok
        · cases ok
      · cases ok
    · cases ok
  · rintro ⟨lit,num,pad,value,check⟩
    simp only [resolve,lit,num,pad,value,check,Bool.and_self,ite_true]

theorem ResolvedBy.padded_text (cert : ResolvedBy f r a) (hit : a.padded = some t) :
    NumericText.Converts t a.value ∧
    codec.asNumber (.primitive (.text t)) = some (.normal a.value) := by
  have proof := cert.exact
  rw [hit,same] at proof
  have parsed := of_decide_eq_true proof
  exact ⟨(NumericText.toNumber_iff _ _).mp parsed,
    by change (NumericText.toNumber t).map _ = _; rw [parsed]; rfl⟩

theorem ResolvedBy.transfers (cert : ResolvedBy .transfer r a) :
    0 ≤ r.expected ∧ r.expected ≤ 255 ∧ DataViews.toIndex a.value = .ok r.expected.toNat := by
  have ok : 0 ≤ r.expected ∧ r.expected ≤ 255 ∧
      (DataViews.toIndex a.value).toOption = some r.expected.toNat :=
    of_decide_eq_true cert.expected
  refine ⟨ok.1,ok.2.1,?_⟩
  have step := ok.2.2
  cases result : DataViews.toIndex a.value with
  | error => rw [result] at step; cases step
  | ok index => rw [result] at step; cases step; rfl

theorem ResolvedBy.clamps (cert : ResolvedBy .slice r a) :
    -32 ≤ r.expected ∧ r.expected ≤ 32 ∧
      ArrayEdit.relative 32 (ArraySearch.truncate a.value) = offset r.expected :=
  of_decide_eq_true cert.expected

theorem ResolvedBy.bound (cert : ResolvedBy .slice r a) : offset r.expected ≤ 32 := by
  rw [← cert.clamps.2.2]
  exact ArrayEdit.relative_le ..

end JsProof.Test262.BufferConversions
