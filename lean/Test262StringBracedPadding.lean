import Test262StringBracedDigits
import Test262StringPointBulkCall
import Test262StringBuildLibrary

/-! The generated eval source has a potentially large run of zeroes.
Keep it symbolic. The complete String.prototype.repeat rule fixes both
conversions, their order, unchanged state and the returned UTF-16 text. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringBraced
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)
open StringPointBulk (initial Names installed mathId powId)

open Strings.Build (Method copies Fits)
def text (s : Text) := Objects.Value.primitive (.text s)

def width := 2^24
def zeros (n : Nat) := List.replicate n '0'
def arg (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

theorem mapped_zeroes (n : Nat) :
    (zeros n).map Char.toNat = copies [48] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeros,List.replicate_succ,List.map_cons,copies]
    exact congrArg (List.cons 48) ih

def Repeated (h : World) (n : Nat) :=
  StringBuild.Listed .times ∧
    Method.times.run ArraySearch.limit StringCalls.ops h (text [48]) [arg n] =
      some ⟨.value ((zeros n).map Char.toNat),h,
        [.text (text [48]) (.normal [48]),.number (arg n) (.normal (.ofNat n))]⟩

theorem repeats (h : World) (exact : ArraySearch.truncate (.ofNat n) = .natural n)
    (fit : Fits ArraySearch.limit (1 * n)) : Repeated h n :=
  ⟨StringBuild.specified .times,
    Strings.Build.times_iff.mpr ⟨rfl,[48],h,.ofNat n,n,rfl,rfl,exact,fit,mapped_zeroes n,rfl⟩⟩

def Power (engine : Engine) :=
  Inputs 2 24 ∧ Names 34 "Math" (.object mathId) ∧ Names mathId "pow" (.object powId) ∧
    engine (.ofNat 2) (.ofNat 24) = .ofNat width ∧ Repeated initial width

theorem power (exact : ExactAt engine 2 24) : Power engine :=
  ⟨⟨rfl,rfl,rfl⟩,installed.2.1,installed.2.2.1,exact,repeats initial rfl (by decide)⟩

/-- The same padding syntax occurs in generated strings, regexp literals
and constructor patterns. Both delimiters carry through to the lexer. -/
def escaped (ds : List Char) := '\\' :: 'u' :: '{' :: (ds ++ ['}'])

def input (left right : List Char) (n : Nat) (ds : List Char) :=
  left ++ escaped (padded n ds) ++ right

def Generated (engine : Engine) (left right ds : List Char) (cp : Nat) :=
  Power engine ∧
  (input left right width ds).length ≤ 9007199254740991 ∧
  CodePoint (padded width ds) cp

theorem formed (exact : ExactAt engine 2 24) (cpOK : CodePoint ds cp)
    (fits : left.length + (3 + (width + ds.length + 1)) + right.length ≤ 9007199254740991) :
    Generated engine left right ds cp := by
  refine ⟨power exact,?_,leading_zeroes width cpOK⟩
  rw [input,escaped,padded,List.length_append,List.length_append,List.length_cons,
    List.length_cons,List.length_cons,List.length_append,List.length_append,List.length_replicate]
  rw [Nat.add_comm 3] at fits
  exact fits

end JsProof.Test262.StringBraced
