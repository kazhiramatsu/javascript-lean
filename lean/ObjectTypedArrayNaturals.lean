import ObjectBufferFloatNaturals
import ObjectTypedArrayElement
import ObjectCountedLoop

/-!
Nonnegative integer stores that preserve the exact Number input.
Both branches use the same byte representation as SetRead.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Objects.TypedArrays.Naturals
open DataViews CountedLoop Values

def Exact (f : Format) (n : Nat) :=
  ∃ word nan, f.encode (value n) = some (word,nan) ∧ f.decode word = value n

theorem unsigned {f : Format} (int : f.floating = false) (raw : f.big = false)
    (pos : f.signed = false) {n : Nat} (size : n ≤ 2^53)
    (bound : n < 256^f.width) : Exact f n := by
  have whole : f.input (value n) = some (.ofNat n) := by
    rw [value,Format.input,raw,int]
    exact congrArg some (integral_exact (n:=.ofNat n) size)
  refine ⟨residue f.width (.ofNat n),false,?_,?_⟩
  · rw [value] at whole
    rw [value,Format.encode,int];dsimp only
    rw [whole]; rfl
  · rw [Format.decode_integral int,f.from_residue,Format.unsigned_interpret pos]
    have equal : Int.ofNat n % (256^f.width : Nat) = Int.ofNat n :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr bound)
    rw [equal,Format.box,raw]
    rfl

theorem half {n : Nat} (fit : n < 2^11) : Exact .float16 n :=
  ⟨_,_,rfl,congrArg (fun x => Value.primitive (.number x))
    (SmallFloat.natural (p:=.half) fit)⟩

theorem single {n : Nat} (fit : n < 2^24) : Exact .float32 n :=
  ⟨_,_,rfl,congrArg (fun x => Value.primitive (.number x))
    (SmallFloat.natural (p:=.single) fit)⟩

theorem double (n : Nat) : Exact .float64 n := ⟨_,_,rfl,Format.binary64 (.ofNat n)⟩

theorem store (a : Fixed) {f : Format} (width : f.width = a.kind.bytes)
    {i n : Nat} (valid : i < a.count) (exact : Exact f n) (little : Bool) (h : Bytes) :
    ∃ k, SetRead a f little i (value n) (value n) h k := by
  obtain ⟨word,nan,encode,decode⟩ := exact
  exact a.setRead little width valid encode decode h

def Preserved (f : Format) (x : Number) :=
  ∃ word nan, f.encode (.primitive (.number x)) = some (word,nan) ∧
    f.decode word = .primitive (.number x)

/-- For unsigned element formats this condition is both necessary
and sufficient. The test applies to the resulting scalar for
any choice of math-library approximation. -/
theorem unsigned_iff {f : Format} (int : f.floating = false) (raw : f.big = false)
    (pos : f.signed = false) (fit : 256^f.width ≤ 2^53) (x : Number) :
    Preserved f x ↔ ∃ k, k < 256^f.width ∧ x = .ofNat k := by
  constructor
  · rintro ⟨word,nan,wrote,read⟩
    have bound := (Format.encoded wrote).1
    refine ⟨word,bound,?_⟩
    have same : Int.ofNat word % (256^f.width : Nat) = Int.ofNat word :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr bound)
    rw [Format.decode_integral int,Format.fromWord,Format.unsigned_interpret pos,same,Format.box,raw] at read
    exact (Datum.number.inj (Value.primitive.inj read)).symm
  · rintro ⟨k,bound,rfl⟩
    exact unsigned int raw pos (Nat.le_trans (Nat.le_of_lt bound) fit) bound

end JsProof.Objects.TypedArrays.Naturals
