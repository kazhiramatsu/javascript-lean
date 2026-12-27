import Test262ForOfTypedImage
import Test262TypedArrayResizeBytes
import ObjectResizableBuffer
import Test262Reflexivity

/-!
ECMA-262 (2025) §§10.4.5, 25.1.3. The resizable buffer has a
fixed *extent* during its ten initialization writes. The slot abstraction
is used only for SetRead at in-bounds indices of this common extent.
This codec certificate covers both byte orders and all twelve built-in
kinds including the clamped, binary16, and two BigInt cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Element Fixed SetRead Witness View)
open JsProof.Objects.Resizable (Block)
open TypedArrayResize (format)

/-- The harness converts the integer candidate to BigInt only for the two
BigInt kinds and their subclasses. -/
def scalar (e : Element) (n : Nat) : Values.Datum :=
  if (format e).big then .big (Int.ofNat n) else .number (.ofNat n)

def conversion (e : Element) (i : Nat) : Objects.Value :=
  if e = .clamped then ByteConversions.input .clamped (.ofNat i)
  else .primitive (scalar e i)

/-- Partial Number(x) on Numbers and nonnegative BigInts. The only
BigInts produced by the supported loop are between 0n and 9n. -/
def observed : Objects.Value → Option Values.Number
  | .primitive (.number v) => some v
  | .primitive (.big (.ofNat n)) => some (.ofNat n)
  | _ => none

theorem number_of_scalar (e : Element) (n : Nat) :
    observed (.primitive (scalar e n)) = some (.ofNat n) := by
  unfold scalar
  split <;> rfl

theorem zero (e : Element) : (format e).decode 0 = .primitive (scalar e 0) := by
  rw [(TypedArrayResize.codec e).2.1]
  cases e <;> rfl

def exactBelow (e : Element) : Nat → Bool
  | 0 => true
  | n+1 => ByteConversions.compare (format e) (conversion e (n % 128)) (scalar e n) &&
      exactBelow e n

theorem exact_at {e : Element} {n i}
    (ok : exactBelow e n = true) (lt : i < n) :
    ByteConversions.Encoded (format e) (conversion e (i % 128)) (scalar e i) := by
  induction n with
  | zero => cases lt
  | succ n ih =>
    rw [exactBelow,Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | h
    · subst i; exact ByteConversions.compare_iff.mp ok.1
    · exact ih ok.2 h

set_option maxHeartbeats 6000000 in
theorem ten (e : Element) : exactBelow e 10 = true := by
  cases e <;> kernel_rfl

def array (e : Element) : Fixed := ⟨1,0,e,10⟩

def Write (e : Element) (little : Bool) (i : Nat) (h k : Bytes) :=
  SetRead (array e) (format e) little i (conversion e (i % 128))
    (.primitive (scalar e i)) h k

theorem put (e : Element) (little : Bool) {i} (ok : i < 10) (h : Bytes) :
    ∃ k, Write e little i h k := by
  obtain ⟨word,nan,encoded,decoded⟩ := exact_at (ten e) ok
  exact (array e).setRead little (TypedArrayResize.codec e).1 ok encoded decoded h

end JsProof.Test262.ForOf.Resize
