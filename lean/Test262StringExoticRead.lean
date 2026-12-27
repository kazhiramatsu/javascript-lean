import Test262StringExoticRun
import Test262PrimitiveDescriptorRead

/-! Retain the declaration, exact binding uses, property spelling and
optional harness metadata. The decimal scanner supplies full tokens.
Only primitive literals and an optional bounded power are key operands. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringExotic
open Values
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BoxedMethod.Parser (literal)
open BigIntMethod.Parser (close)

def key : Reader Subscript
  | .word "Math" :: .dot :: .word "pow" :: .lp :: .decimal x :: .comma ::
      .decimal n :: .rp :: .sign true :: .decimal d :: rest => do
    guard (x ≤ 16 && n ≤ 53 && d ≤ 4294967295 && x^n ≤ 9007199254740992)
    return (.powerMinus x n d,rest)
  | xs => do
    let (d,rest) ← literal xs
    return (.literal d,rest)

def subscript : Reader Subscript
  | .lb :: xs => do
    let (q,.rb :: tail) ← key xs | none
    return (q,tail)
  | .dot :: .word name :: xs =>
    if identifier name then some (.literal (.text (Assignments.ascii name)),xs) else none
  | _ => none

def field : Reader Text
  | .lb :: .text name :: .rb :: xs => some (name,xs)
  | .dot :: .word name :: xs =>
    if identifier name then some (Assignments.ascii name,xs) else none
  | _ => none

def write (name : String) : Reader (Option (Text × Datum))
  | .word x :: xs =>
    if x = name then do
      let (field,.gt :: ys) ← field xs | none
      let (d,.semi :: rest) ← literal ys | none
      return (some (field,d),rest)
    else some (none,.word x :: xs)
  | xs => some (none,xs)

def assertion (name : String) : Reader Assertion
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x :: xs => do
    guard (x = name)
    let (q,.comma :: ys) ← subscript xs | none
    let (d,rest) ← literal ys
    return (.same q d,← close none rest)
  | .word "verifyProperty" :: .lp :: .word x :: .comma :: .text k :: .comma ::
      .lc :: xs => do
    guard (x = name)
    let (⟨none,some w,some e,some c⟩,tail) ← PrimitiveDescriptor.Parser.fields 4 {} xs | none
    match tail with
    | [] => return (.verify k w e c,[])
    | .semi :: ys => return (.verify k w e c,ys)
    | _ => none
  | _ => none

def assertions (name : String) : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (a,tail) ← assertion name xs
    return a :: (← assertions name n tail)

def input : Reader (Bool × Text)
  | .word "new" :: .word "String" :: .lp :: .text s :: .rp :: xs => some ((true,s),xs)
  | .word "String" :: .lp :: .text s :: .rp :: xs => some ((false,s),xs)
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "var" :: .word name :: .gt :: xs := ts.map Lex.Token.kind | none
  guard (Realm.scriptIdentifier name)
  let ((construct,s),.semi :: ys) ← Parser.input xs | none
  let (write,tail) ← Parser.write name ys
  let (a,more) ← Parser.assertion name tail
  return ⟨⟨construct,s,write⟩,a :: (← Parser.assertions name more.length more)⟩

end JsProof.Test262.StringExotic
