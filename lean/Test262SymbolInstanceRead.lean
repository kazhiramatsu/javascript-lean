import Test262SymbolInstanceRun

/-! Closed declarations and exact references, including the distinction
between the Symbol function, a primitive produced by Symbol and a
wrapper made with Object. Only argument-free invocation is observed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.SymbolInstance
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)

def symbol : Reader (Option Values.Text)
  | .word "Symbol" :: .lp :: .rp :: rest => some (none,rest)
  | .word "Symbol" :: .lp :: .text d :: .rp :: rest => some (some d,rest)
  | _ => none

def input : Reader (Bool × Option Values.Text)
  | .word "Object" :: .lp :: xs => do
    let (d,.rp :: rest) ← symbol xs | none
    return ((true,d),rest)
  | xs => do
    let (d,rest) ← symbol xs
    return ((false,d),rest)

def global : Reader Global
  | .word "Symbol" :: xs => some (.symbol,xs)
  | .word "Object" :: xs => some (.object,xs)
  | .word "BigInt" :: xs => some (.bigInt,xs)
  | _ => none

def view : Reader View
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: xs => do
    let ((boxed,d),.rp :: .dot :: .word "constructor" :: .comma :: tail) ← input xs | none
    let (expected,rest) ← global tail
    return (⟨boxed,d,expected⟩,← close none rest)
  | _ => none

def failure : Reader Error
  | .word "TypeError" :: tail => some (.typeError,tail)
  | .word "RangeError" :: tail => some (.rangeError,tail)
  | .word "ReferenceError" :: tail => some (.referenceError,tail)
  | _ => none

def attempt (plain box : String) : Reader Attempt
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => do
    let (expected,.comma :: .word "function" :: .lp :: .rp :: .lc :: xs) ← failure xs | none
    let (mode,xs) := match xs with
      | .word "new" :: rest => (PrimitiveDispatch.Mode.construct,rest)
      | rest => (PrimitiveDispatch.Mode.call,rest)
    let .word callee :: .lp :: .rp :: tail := xs | none
    guard (callee = plain ∨ callee = box)
    return (⟨decide (callee = box),mode,expected⟩,← close none (← blockEnd tail))
  | _ => none

def all (reader : Reader A) : Nat → Tokens → Option (List A)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (x,rest) ← reader xs
    return x :: (← all reader n rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let input := BigIntMethod.kinds false ts
  if let some ((name,d),xs) := SymbolAutoBox.Parser.binding input then
    let .word kind :: .word box :: .gt :: xs := xs | none
    guard ((kind = "let" ∨ kind = "const" ∨ kind = "var") ∧
      Realm.scriptIdentifier box ∧ box ≠ name)
    let ((true,value),.semi :: tail) ← Parser.input xs | none
    let calls ← Parser.all (Parser.attempt name box) tail.length tail
    return .pair ⟨d,value,calls⟩
  return .lineage (← Parser.all Parser.view input.length input)

end JsProof.Test262.SymbolInstance
