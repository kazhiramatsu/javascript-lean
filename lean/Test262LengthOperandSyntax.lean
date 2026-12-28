import Test262LengthOperandRun
import Test262LengthOperandLex

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.LengthOperand
open KeyOperand (K Tokens Reader)
open Values (Text)

def operand : Reader Operand
  | .lc :: ts => do
    let (fields,xs) ← KeyOperand.entries 12 ts
    return (.record fields,xs)
  | ts => match KeyOperand.scalar ts,ts with
    | some (d,xs),_ => some (.literal d,xs)
    | none,.word x::xs => some (.reference x,xs)
    | _,_ => none

def inlineArgument : Reader Operand
  | .lc :: ts => do
    let (key,xs) ← KeyOperand.name ts
    guard (key == Assignments.ascii "value")
    let (arg,tail) ← operand xs
    match tail with
    | .rc :: rest | .comma :: .rc :: rest => return (arg,rest)
    | _ => none
  | _ => none

def attr : Reader Attr
  | .word x :: xs => some (.named x,xs)
  | ts => do let (a,xs) ← inlineArgument ts;return (.inlineData a,xs)

def added : Reader Setup
  | .word "var" :: .word name :: .eq :: ts => do
    let (arg,.semi :: xs) ← inlineArgument ts | none
    return (.descriptor name arg,xs)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: .comma ::
      .str name :: .comma :: ts => do
    guard (name == Assignments.ascii "value")
    let (arg,.rp :: .semi :: xs) ← inlineArgument ts | none
    return (.define x arg,xs)
  | _ => none

def preamble : Nat → Reader (List Setup)
  | 0,_ => none
  | n+1,ts => do
    if let some (s,more) := added ts then
      let (rest,tail) ← preamble n more
      return (s::rest,tail)
    let some (other,more) := KeyOperand.item ts | return ([],ts)
    let (rest,tail) ← preamble n more
    return (.localInit other::rest,tail)

def call (arrayName : String) : Reader (Bool × Attr)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: .comma ::
      .str key :: .comma :: ts => do
    guard (x == arrayName && key == Assignments.ascii "length")
    let (arg,.rp :: .semi :: tail) ← attr ts | none
    return ((false,arg),tail)
  | .word "Object" :: .dot :: .word "defineProperties" :: .lp :: .word x :: .comma ::
      .lc :: ts => do
    guard (x == arrayName)
    let (key,xs) ← KeyOperand.name ts
    guard (key == Assignments.ascii "length")
    let (arg,.rc :: .rp :: .semi :: tail) ← attr xs | none
    return ((true,arg),tail)
  | _ => none

def request (x : String) : Reader (Bool × Attr × Expect)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word err :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: ts => do
    let expected ← match err with
      | "TypeError" => some Expect.typeError
      | "RangeError" => some Expect.rangeError
      | _ => none
    let ((many,d),.rc :: .rp :: .semi :: tail) ← call x ts | none
    return ((many,d,expected),tail)
  | ts => do
    let ((many,d),tail) ← call x ts
    return ((many,d,.normal),tail)

def evidence (x : String) : Reader Test
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word y ::
      .dot :: .word "length" :: .comma :: .number n 0 :: more => do
    guard (x == y && n ≤ 9007199254740991)
    return (.length n,← KeyOperand.message more)
  | ts => do
    let (.marker y b,rest) ← KeyOperand.evidence none ts | none
    return (.flag y b,rest)

def tests (x : String) : Nat → Tokens → Option (List Test)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (e,xs) ← evidence x ts
    return e :: (← tests x n xs)

end JsProof.Test262.LengthOperand
