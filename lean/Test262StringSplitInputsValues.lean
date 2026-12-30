import Test262StringSplitArray
import Test262RegExpSymbolCall
import ObjectGlobalVar

/-! The undefined sentinel survives ToString(separator). A literal of
the same spelling is a different separator. Limits go through ToUint32. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 2048
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitInputs
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplit (Dense dense Applied applied)

inductive Term where
  | self
  | literal (value : Text)
  deriving Lean.ToExpr

def Term.eval (s : Text) : Term → Text
  | .self => s
  | .literal v => v

structure Row where
  separator : Option Term
  bound : Option Int
  expected : List Term
  deriving Lean.ToExpr

structure Program where
  name : String
  subject : Text
  rows : List Row
  deriving Lean.ToExpr

def delimiter (s : Text) : Option Term → Datum
  | none => .undef
  | some x => .text (x.eval s)

def count : Option Int → Datum
  | none => .undef
  | some n => .number (.ofInt n)

theorem limits :
    StringSplit.limit (count none) = some 4294967295 ∧
    StringSplit.limit (count (some (-1))) = some 4294967295 ∧
    StringSplit.limit (count (some 0)) = some 0 ∧
    StringSplit.limit (count (some 1)) = some 1 := ⟨rfl,rfl,rfl,rfl⟩

theorem undefined_fields (s : Text) :
    StringSplit.Fields s (.plain .undef) (count none) [s] ∧
    StringSplit.Fields s (.plain .undef) (count (some (-1))) [s] ∧
    StringSplit.Fields s (.plain .undef) (count (some 1)) [s] ∧
    StringSplit.Fields s (.plain .undef) (count (some 0)) [] :=
  ⟨StringSplit.computed rfl,StringSplit.computed rfl,StringSplit.computed rfl,StringSplit.computed rfl⟩

theorem distinct_separators (s q : Text) :
    StringSplit.optional (delimiter s none) q = none ∧
    StringSplit.optional (delimiter s (some (.literal q))) q = some q := ⟨rfl,rfl⟩

end JsProof.Test262.StringSplitInputs
