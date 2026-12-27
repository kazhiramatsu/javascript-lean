import Test262TypedArrayBigRun

/-! A closed helper callback with an explicit exclusion of immutable
buffers. Only direct writes and primitive observations are permitted.
At least one string conversion or numeric power is required. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TypedArrayBigConversion
open Objects
open TypedArrayBrands (Reader Tokens)
open TypedArrayDetach.Parser (declaration distinct start)
open TypedArrayIndex.Parser (key target ctor finish)
open BigIntConversion.Parser (literal close)

abbrev lexAll := BigIntScan.lexAll

def operand : Reader Operand
  | .word "Math" :: .dot :: .word "pow" :: .lp :: .decimal i :: .comma ::
      .decimal j :: .rp :: rest => do
    guard (i ≤ 2^53 ∧ j ≤ 2^53)
    return (.power (.ofNat i) (.ofNat j),rest)
  | .word "Symbol" :: .lp :: .rp :: xs => some (.literal (.symbol 0),xs)
  | xs => do
    let (v,rest) ← literal xs
    return (.literal (.primitive v),rest)

def assignment (sample : String) (answer : Verdict) : Reader Op
  | .word receiver :: .lb :: xs => do
    guard (sample == receiver)
    let (k,.rb :: .gt :: tail) ← key xs | none
    let (rhs,.semi :: rest) ← operand tail | none
    return (.write k rhs answer,rest)
  | _ => none

def action (sample : String) : Reader Op
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let ((access,k),.comma :: xs) ← target sample [] xs | none
    let (v,tail) ← literal xs
    return (.query ⟨access,k,v⟩,← close tail)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let answer ← match name with
      | "SyntaxError" => some Verdict.syntaxError
      | "TypeError" => some Verdict.typeError
      | _ => none
    let (op,.rc :: tail) ← assignment sample answer xs | none
    return (op,← close tail)
  | xs => assignment sample .success xs

def actions (sample : String) : Nat → Reader (List Op)
  | 0,_ => none
  | _+1,.rc :: tail => some ([],tail)
  | n+1,xs => do
    let (op,xs) ← action sample xs
    let (ops,tail) ← actions sample n xs
    return (op :: ops,tail)

def observes : Op → Bool
  | .query .. | .write _ _ .syntaxError | .write _ _ .typeError => true
  | _ => false

def converts : Op → Bool
  | .write _ (.literal (.primitive (.text _))) _ | .write _ (.power ..) _ => true
  | _ => false

def readProgram (ts : Tokens) : Option Program := do
  let ((.big,base,some maker),xs) ← start ts | none
  let (name,xs) ← declaration xs
  guard (distinct [name,base,maker])
  let (cells,xs) ← ctor .big base (some maker) xs
  let (ops,tail) ← actions name (xs.length+1) xs
  let .comma :: args := tail | none
  guard (finish true (.comma :: args) && ops.any observes && ops.any converts)
  return ⟨cells,ops⟩

def parse (ts : Lex.Tokens) := readProgram (ts.map Lex.Token.kind)

end JsProof.Test262.TypedArrayBigConversion
