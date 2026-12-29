import Test262AtomicStoreViewsInput

/-!
The store conversion, the expected result and the ordinary control assignment are evaluated independently. Unsupported numeric conversions stop the proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicStoreViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

open Values (Datum)
open AtomicViews (Instruction Accessed History Visits span comparison)

def toNumber : Datum → Option Number
  | .number x => some x
  | .text s => NumericText.toNumber s
  | .undef => some .nan
  | _ => none

def toBigInt : Datum → Option Int
  | .big z => some z
  | .text s => BigIntText.parse s
  | _ => none

def store : Bool → Datum → Option Scalar
  | true,x => do pure (.big (← toBigInt x))
  | false,x => do
    match Objects.ArraySearch.truncate (← toNumber x) with
    | .natural n => pure (.number n)
    | .negative n => pure (.number (.negSucc n))
    | _ => none

/-- The source's ToInteger function explicitly tests NaN, then zero and
infinities, and otherwise calls floor on a nonnegative magnitude. -/
def helper (n : Number) : Option Number :=
  if n.isNaN then some .posZero
  else if n.strictEqual .posZero || !n.isFinite then some n
  else if n.lt .posZero then (TryInteger.floor n.negate).map Number.negate
  else TryInteger.floor n

inductive Branch (n : Number) : Number → Prop where
  | nan : n.isNaN = true → Branch n .posZero
  | same : n.isNaN = false → (n.strictEqual .posZero || !n.isFinite) = true → Branch n n
  | negative : n.isNaN = false → (n.strictEqual .posZero || !n.isFinite) = false →
      n.lt .posZero = true → TryInteger.Floor n.negate result → Branch n result.negate
  | nonnegative : n.isNaN = false → (n.strictEqual .posZero || !n.isFinite) = false →
      n.lt .posZero = false → TryInteger.Floor n result → Branch n result

theorem branches (ok : helper n = some result) : Branch n result := by
  rw [helper] at ok
  split at ok
  next yes => cases ok; exact .nan yes
  next no =>
    have a := Bool.eq_false_iff.mpr no
    split at ok
    next yes => cases ok; exact .same a yes
    next miss =>
      have b := Bool.eq_false_iff.mpr miss
      split at ok
      next negative =>
        cases h : TryInteger.floor n.negate <;> rw [h] at ok <;> cases ok
        exact .negative a b negative (TryInteger.floor_sound h)
      next positive =>
        exact .nonnegative a b (Bool.eq_false_iff.mpr positive) (TryInteger.floor_sound ok)

def reference : Bool → Datum → Option Objects.Value
  | true,x => do pure (.primitive (.big (← toBigInt x)))
  | false,x => do pure (.primitive (.number (← helper (← toNumber x))))

def control : Bool → Datum → Option Scalar
  | true,x => do pure (.big (← toBigInt x))
  | false,x => do pure (.number (Objects.DataViews.integral (← toNumber x)))

def Item.reduce (big : Bool) (x : Item) : Option (Scalar × Scalar) := do
  let target ← store big x.output
  let result ← reference big x.output
  guard (target.value = result)
  let sample ← control big x.output
  pure (target,sample)

structure Worked (big : Bool) (x : Item) (t s : Scalar) : Prop where
  target : store big x.output = some t
  expected : reference big x.output = some t.value
  assign : control big x.output = some s

theorem worked_iff : x.reduce big = some (t,s) ↔ Worked big x t s := by
  constructor
  · intro ok
    obtain ⟨u,first,rest⟩ := unpack ok
    obtain ⟨r,second,rest⟩ := unpack rest
    obtain ⟨_,check,rest⟩ := unpack rest
    obtain ⟨v,last,done⟩ := unpack rest
    cases done
    rw [guard] at check
    split at check
    next equal => exact ⟨first,equal.symm ▸ second,last⟩
    next => cases check
  · intro ok
    refine repack ok.target (repack ok.expected ?_)
    exact repack (show guard (t.value = t.value) = some () from
      by rw [guard,ite_eq_left rfl]; rfl) (repack ok.assign rfl)

theorem Worked.number (ok : Worked false x t s) :
    ∃ n result, toNumber x.output = some n ∧ Branch n result ∧
      t.value = .primitive (.number result) := by
  obtain ⟨n,first,rest⟩ := unpack ok.expected
  obtain ⟨v,floor,done⟩ := unpack rest
  exact ⟨n,v,first,branches floor,(Option.some.inj done).symm⟩

theorem Worked.big (ok : Worked true x t s) :
    ∃ z, toBigInt x.output = some z ∧ t = .big z ∧ s = .big z := by
  obtain ⟨z,first,last⟩ := unpack ok.target
  have eq : control true x.output = some (.big z) := repack first rfl
  exact ⟨z,first,(Option.some.inj last).symm,Option.some.inj (ok.assign.symm.trans eq)⟩



/-- Control assignment first performs ToNumber or ToBigInt. This is
exactly the word committed by the integer control instruction, even
when the original Number is NaN or has a fractional part. -/
def laneValue : Bool → Datum → Option Objects.Value
  | true,x => do pure (.primitive (.big (← toBigInt x)))
  | false,x => do pure (.primitive (.number (← toNumber x)))

theorem control_input {f : Format} (regular : f.floating = false)
    (ok : control f.big x = some s) (stored : AtomicCell.integer f s = some z) :
    ∃ v, laneValue f.big x = some v ∧ f.input v = some z := by
  cases kind : f.big <;> rw [kind] at ok
  · obtain ⟨n,first,done⟩ := unpack ok
    cases done
    refine ⟨_,repack first rfl,?_⟩
    rw [Format.input,kind,regular]
    rw [AtomicCell.integer,kind] at stored
    split at stored
    · exact stored
    · cases stored
  · obtain ⟨n,first,done⟩ := unpack ok
    cases done
    refine ⟨_,repack first rfl,?_⟩
    rw [Format.input,kind]
    rw [AtomicCell.integer,kind] at stored
    exact stored

theorem Worked.encoded {f : Format} (ok : Worked f.big x t s) (regular : f.floating = false)
    (stored : AtomicCell.integer f s = some z) :
    ∃ v, laneValue f.big x.output = some v ∧
      f.encode v = some (residue f.width z,false) ∧
      f.encode s.value = some (residue f.width z,false) := by
  obtain ⟨v,first,actual⟩ := control_input regular ok.assign stored
  refine ⟨v,first,?_,AtomicCell.integer_encoded regular stored⟩
  unfold Format.encode
  rw [regular]
  exact repack actual rfl

end JsProof.Test262.AtomicStoreViews
