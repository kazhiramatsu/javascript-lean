import Test262AtomicAccessGate
import Test262Reflexivity
import ObjectDataViewIndex
import Test262NumberText
import Test262GeneratorMetaSyntax
import Test262AsyncFromSyncSyntax

/-!
The seven out-of-bounds index recipes in testAtomics.js. Integer, Infinity, and object cases go through ToIndex. Only the final case skips non-callable valueOf and invokes toString. The source never supplies the result of parsing the decimal string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAccess
open JsProof.Objects.TypedArrays (Element Witness Fixed)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)

inductive Hook where
  | valueOf | toString | poison
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Index where
  | literal (n : Number) | byValue (n : Number) | byString (s : Text)
  | poison
  deriving Repr

def numberIndex (n : Number) : Except Fault Nat :=
  match Objects.DataViews.toIndex n with
  | .ok i => .ok i
  | .error _ => .error .rangeError

theorem numberIndex_iff {n i} : numberIndex n = .ok i ↔
    Objects.ArraySearch.truncate n = .natural i ∧ i ≤ Objects.ArraySearch.limit := by
  rw [← Objects.DataViews.toIndex_iff,numberIndex]
  cases Objects.DataViews.toIndex n <;> simp

structure Conversion where
  result : Except Fault Nat
  hooks : List Hook

def convert : Index → Option Conversion
  | .literal n => some ⟨numberIndex n,[]⟩
  | .byValue n => some ⟨numberIndex n,[.valueOf]⟩
  | .byString s => do
    let n ← NumericText.toNumber s
    pure ⟨numberIndex n,[.toString]⟩
  | .poison => some ⟨.error .test262Error,[.poison]⟩

theorem string_conversion {n s} (rendered : NumberText.render n = some s) :
    convert (.byString s) =
      some ⟨numberIndex (NumberText.canonical n),[.toString]⟩ := by
  rw [convert,NumberText.roundtrip rendered]
  rfl

inductive Edge where
  | minusOne | endAt | twice | positiveInfinity | negativeInfinity
  | valueOf | string
  deriving Lean.ToExpr, DecidableEq, Repr

def edges : List Edge :=
  [.minusOne,.endAt,.twice,.positiveInfinity,.negativeInfinity,.valueOf,.string]

def Edge.make (length : Nat) : Edge → Option Index
  | .minusOne => some (.literal (.ofInt (-1)))
  | .endAt => some (.literal (.ofNat length))
  | .twice => some (.literal (.ofNat (length * 2)))
  | .positiveInfinity => some (.literal .posInfinity)
  | .negativeInfinity => some (.literal .negInfinity)
  | .valueOf => some (.byValue (.ofNat length))
  | .string => do
    let s ← NumberText.render (.ofNat length)
    pure (.byString s)

def Edge.hooks : Edge → List Hook
  | .valueOf => [.valueOf]
  | .string => [.toString]
  | _ => []

def Conversion.request (c : Conversion) (record : List Hook → S → S) : Request S :=
  fun s => (c.result,record c.hooks s)

/-- All harness range generators preserve the intended distinction
between ToIndex rejection and access at a valid but excessive index. -/
def Edge.outcome (length : Nat) : Edge → Except Fault Nat
  | .minusOne | .positiveInfinity | .negativeInfinity => .error .rangeError
  | .twice => .ok (length * 2)
  | _ => .ok length

def Edge.expected (length : Nat) (e : Edge) : Conversion :=
  ⟨e.outcome length,e.hooks⟩

/-- The harness layouts yield exactly three possible element counts. -/
theorem Edge.generated (e : Edge) {n : Nat} (ok : n = 2 ∨ n = 4 ∨ n = 8) :
    (e.make n).bind convert = some (e.expected n) := by
  rcases ok with rfl | rfl | rfl <;> cases e <;> kernel_rfl

theorem Edge.fails (e : Edge) (valid : validate op x = some c)
    (record : List Hook → S → S) (s : S) :
    access op x ((e.expected c.count).request record) s =
      (.error .rangeError,record e.hooks s) := by
  cases e
  · exact index_throw valid rfl
  · exact too_large (i:=c.count) valid rfl (Nat.le_refl _)
  · exact too_large (i:=c.count*2) valid rfl (by rw [Nat.mul_two]; exact Nat.le_add_right _ _)
  · exact index_throw valid rfl
  · exact index_throw valid rfl
  · exact too_large (i:=c.count) valid rfl (Nat.le_refl _)
  · exact too_large (i:=c.count) valid rfl (Nat.le_refl _)

end JsProof.Test262.AtomicAccess
