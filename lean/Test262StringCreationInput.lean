import Test262StringCreationTerms
import Test262StringRoundMVRead
import Test262StringCreationScan

/-! Closed operands and string-valued comparisons. Every plus is
guaranteed a string operand on the right. The only division rule
is ECMA-262 (2025) §6.1.6.1.5 step 1, with NaN on the right. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCreation
open Objects.Strings (allowed)
open Values (Text Number Datum)
open StringScripts (codec)

def nanQuotient (_ : Number) (denominator : Text) : Option Datum :=
  if codec.parse denominator = some .nan then some (.number .nan) else none

theorem quotient_iff :
    nanQuotient x s = some d ↔ NumericText.toNumber s = some .nan ∧ d = .number .nan := by
  change _ ↔ codec.parse s = some .nan ∧ d = _
  rw [nanQuotient]
  split
  next eq =>
    constructor
    · intro ok; cases ok;exact ⟨eq,rfl⟩
    · rintro ⟨_,rfl⟩;rfl
  next no => exact ⟨fun ok => (by cases ok), fun ok => False.elim (no ok.1)⟩

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

def datum : Reader Datum
  | .word "undefined" :: tail => some (.undef,tail)
  | .word "null" :: tail => some (.null,tail)
  | .word "NaN" :: tail => some (.number .nan,tail)
  | .word "true" :: tail => some (.flag true,tail)
  | .word "false" :: tail => some (.flag false,tail)
  | .text s :: tail => some (.text s,tail)
  | .bigint n :: tail => some (.big n,tail)
  | xs => do
    let (n,tail) ← StringRoundMV.Parser.literal xs
    return (← numeric n,tail)

def head : Reader Datum
  | .lp :: ts => do
    let (.number n,.word "/" :: .text denominator :: .rp :: tail) ← datum ts | none
    return (← nanQuotient n denominator,tail)
  | ts => datum ts

def more (s : Text) : Tokens → Text × Tokens
  | .sign false :: .text t :: tail => more (s ++ t) tail
  | tail => (s,tail)

def text : Reader Text := fun ts => do
  let (d,tail) ← head ts
  let (s,rest) ← match tail with
    | .sign false :: .text t :: tail => do
      let base ← codec.render d
      pure (more (base ++ t) tail)
    | rest => do
      let .text s := d | none
      pure (s,rest)
  guard (allowed s)
  return (s,rest)

def items (bracket : Bool) : Nat → Reader (List Datum)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rb :: rest := ts then guard bracket;return ([],rest)
    if let .rp :: rest := ts then guard (!bracket);return ([],rest)
    let (d,tail) ← datum ts
    match tail with
    | .rb :: rest => guard bracket;return ([d],rest)
    | .rp :: rest => guard (!bracket);return ([d],rest)
    | .comma :: rest =>
      let (list,rest) ← items bracket n rest
      return (d :: list,rest)
    | _ => none

def input : Reader Argument
  | .word "Symbol" :: .lp :: .rp :: tail
  | .word "Symbol" :: .lp :: .word "undefined" :: .rp :: tail => some (.symbol none,tail)
  | .word "Symbol" :: .lp :: .text d :: .rp :: tail => some (.symbol (some d),tail)
  | .word "eval" :: .lp :: .rp :: tail => some (.emptyEval,tail)
  | .lc :: .rc :: tail => some (.emptyObject,tail)
  | .word "new" :: .word "Array" :: .lp :: xs => do
    let (ds,rest) ← items false xs.length xs
    return (.array ds,rest)
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: .lp :: .rp :: xs =>
    some (.immediate none,xs)
  | .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .lb :: xs => do
    let (ds,rest) ← items true xs.length xs
    let .lp :: .rp :: tail ← blockEnd rest | none
    return (.immediate (some ds),tail)
  | ts => do
    let (d,tail) ← datum ts
    return (.value d,tail)

def argumentList : Reader Argument
  | .rp :: xs => some (.missing,xs)
  | xs => do
    let (d,.rp :: tail) ← input xs | none
    return (d,tail)

def invocation : Reader Invocation
  | .word "new" :: .word "String" :: .lp :: xs => do
    let (a,tail) ← argumentList xs
    return (⟨true,a⟩,tail)
  | .word "new" :: .word "String" :: xs => some (⟨true,.missing⟩,xs)
  | .word "String" :: .lp :: xs => do
    let (a,tail) ← argumentList xs
    return (⟨false,a⟩,tail)
  | _ => none

end Parser
end JsProof.Test262.StringCreation
