import Test262BoxedMethodInputs

/-! A setup immediately precedes its only use, either at Script
level or inside the observed block. No closure captures an uninitialized
binding. Only a fixed, unreachable throw can follow the rejected call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.BoxedMethod
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)
open BoxedBrand (Transfer)

def resultBinding (name : String) : Tokens → Option Tokens
  | .word "var" :: .word result :: .gt :: xs => do
    guard (Realm.scriptIdentifier result ∧ name ≠ result)
    return xs
  | xs => some xs

def call (name : String) (x : Transfer) : Reader (List Values.Datum) := fun ts => do
  let .word base :: .dot :: .word field :: xs ← resultBinding name ts | none
  guard (base = name ∧ field = x.name)
  args xs

def targetWith (outer : Option (String × Transfer)) : Reader (String × Transfer) :=
  match outer with
  | some pair => fun xs => some (pair,xs)
  | none => bind

def error : String → Option Error
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | "ReferenceError" => some .referenceError
  | _ => none

def callback : Tokens → Option Tokens
  | .lp :: .rp :: .word "=>" :: .lc :: xs
  | .word "function" :: .lp :: .rp :: .lc :: xs => some xs
  | _ => none

def observed (outer : Option (String × Transfer)) : Reader Loan
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word expected :: .comma :: xs => do
    let ((name,x),inside) ← targetWith outer (← callback xs)
    let (params,tail) ← call name x inside
    return (⟨x,params,.throws,← error expected⟩,← close none (← blockEnd tail))
  | .word "try" :: .lc :: xs => do
    let ((name,x),inside) ← targetWith outer xs
    let (params,.semi :: tail) ← call name x inside | none
    let .word "catch" :: .lp :: .word variableName :: .rp :: .lc :: .word "assert" :: .lp ::
      .word read :: .word "instanceof" :: .word expected :: tail ←
        BigIntConversion.Parser.failBody tail | none
    guard (Realm.scriptIdentifier variableName ∧ read = variableName)
    let .rc :: rest ← close none tail | none
    return (⟨x,params,.caught,← error expected⟩,rest)
  | _ => none

def statement : Reader Statement := fun ts => do
  if let some (x,tail) := direct ts then return (.direct x,tail)
  if let some (pair,tail) := bind ts then
    let (loan,rest) ← observed (some pair) tail
    return (.loan loan,rest)
  let (loan,rest) ← observed none ts
  return (.loan loan,rest)

def statements : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (s,rest) ← statement xs
    return s :: (← statements n rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program :=
  Parser.statements ts.length (BigIntMethod.kinds false ts)

end JsProof.Test262.BoxedMethod
