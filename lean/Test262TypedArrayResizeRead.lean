import Test262TypedArrayResizeSyntax

/-! The complete body of every try and catch, the final fallback throw,
the helper's passthrough selection and the two typeof checks are parsed.
The assertion does not supply an expected result to the call reader. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.TypedArrayResize

namespace Parser
open TypedArrayBrands (Tokens Reader)
open TypedArrayDetach.Parser (distinct safe)

structure Names where
  ctor : String
  width : String
  buffer : String
  array : String

def Names.bindings (n : Names) := [n.ctor,n.width,n.buffer,n.array]

def typeCheck (global : String) : Reader (String × Values.Text)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" :: .word obj ::
    .dot :: .word "prototype" :: .dot :: .word op :: .comma :: .text text :: rest => do
    guard (obj = global)
    return ((op,text),← AccessorScripts.Parser.endAssertion rest)
  | _ => none

def units (width : String) : Reader Nat
  | .word key :: .word "*" :: .decimal factor :: rest => do
    guard (key = width ∧ factor ≤ 64)
    return (factor,rest)
  | .word key :: rest => if key = width then some (1,rest) else none
  | _ => none

def setup (ctor : String) : Reader (Names × Setup)
  | .word "var" :: .word width :: .gt :: .word c :: .dot :: .word "BYTES_PER_ELEMENT" ::
    .semi :: .word "var" :: .word buffer :: .gt :: .word "new" :: .word "ArrayBuffer" ::
    .lp :: rest => do
    let (n,.comma :: .lc :: .word "maxByteLength" :: .colon :: rest) ← units width rest | none
    let (limit,.rc :: .rp :: .semi :: .word "var" :: .word array :: .gt :: .word "new" ::
      .word make :: .lp :: .word buf :: .comma :: rest) ← units width rest | none
    let (off,.comma :: .decimal count :: .rp :: .semi :: rest) ← units width rest | none
    guard (c = ctor ∧ make = ctor ∧ buffer = buf ∧ count ≤ 64)
    return ((⟨ctor,width,buffer,array⟩,⟨n,limit,off,count⟩),rest)
  | _ => none

def requested (n : Names) : Reader Size
  | .word "try" :: .lc :: .word buf :: .dot :: .word "resize" :: .lp :: xs => do
    guard (buf = n.buffer)
    let (units,tail) ← units n.width xs
    match tail with
    | .rp :: .semi :: rest => return (⟨units,0⟩,rest)
    | .sign true :: .decimal less :: .rp :: .semi :: rest => do
      guard (less ≤ 4096)
      return (⟨units,less⟩,rest)
    | _ => none
  | _ => none

def args : Reader Args
  | .rp :: xs => some (.empty,xs)
  | .decimal 0 :: .rp :: xs => some (.zero,xs)
  | .bigint 0 :: .rp :: xs => some (.bigZero,xs)
  | .decimal 0 :: .comma :: .decimal 0 :: .rp :: xs => some (.twoZeros,xs)
  | .text sep :: .rp :: xs => if sep = Assignments.ascii "," then some (.comma,xs) else none
  | .lp :: .rp :: .word "=>" :: .lc :: .rc :: .rp :: xs => some (.callback .empty,xs)
  | .lp :: .rp :: .word "=>" :: .decimal 0 :: .rp :: xs => some (.callback .zero,xs)
  | .lp :: .rp :: .word "=>" :: .bigint 0 :: .rp :: xs => some (.callback .bigZero,xs)
  | _ => none

def method (n : Names) : Reader Call
  | .word arr :: .dot :: .word name :: .lp :: xs => do
    guard (arr = n.array)
    let (args,.semi :: rest) ← args xs | none
    let call : Call := ⟨← Op.parse name,args⟩
    guard call.supported
    return (call,rest)
  | _ => none

def handler (reserved : List String) : Tokens → Option Tokens
  | .rc :: .word "catch" :: .lp :: .word caught :: .rp :: .lc :: rest => do
    guard (safe caught && !reserved.contains caught)
    return rest
  | _ => none

def step (n : Names) (ts : Tokens) : Option (Step × Tokens) := do
  let (size,ts) ← requested n ts
  let .rc :: ts ← handler n.bindings ts | none
  let (op,ts) ← method n ts
  return (⟨size,op⟩,ts)

def bindException (expected : String) : Reader Exception
  | .word name :: .gt :: .word exc :: .semi :: xs => do
    guard (name = expected)
    let e ← match exc with
      | "TypeError" => some TypedArrayDetach.ErrorName.typeError
      | "RangeError" => some TypedArrayDetach.ErrorName.rangeError
      | "Test262Error" => some TypedArrayDetach.ErrorName.testError
      | _ => none
    return (e,xs)
  | _ => none

def test (n : Names) (expect : String) : Reader Call
  | .rc :: .word "assert" :: .dot :: .word "throws" :: .lp :: .word read :: .comma ::
    .lp :: .rp :: .word "=>" :: .lc :: rest => do
    guard (read = expect)
    let (op,.word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
      .text _ :: .rp :: .semi :: .rc :: rest) ← method n rest | none
    return (op,← AccessorScripts.Parser.endAssertion rest)
  | _ => none

def program (ts : Tokens) : Option Program := do
  let ((methodName,ty),rest) ← typeCheck "TypedArray" ts
  let (("resize",resizeTy),.word helper :: .lp :: .word ctor :: .word "=>" :: .lc :: rest) ←
    typeCheck "ArrayBuffer" rest | none
  let family ← TypedArrayInheritance.Parser.family helper
  let ((names,setup),rest) ← setup ctor rest
  let (a,rest) ← step names rest
  let (b,.word "var" :: .word expected :: .semi :: rest) ← step names rest | none
  guard (distinct (expected :: names.bindings))
  let (size,rest) ← requested names rest
  let (yes,rest) ← bindException expected rest
  let rest ← handler (expected :: names.bindings) rest
  let (no,rest) ← bindException expected rest
  let (c,[.rc,.comma,.word "null",.comma,.lb,.text selector,.rb,.rp,.semi]) ←
    test names expected rest | none
  guard (selector = Assignments.ascii "passthrough")
  return ⟨← Op.parse methodName,ty,resizeTy,family,setup,a,b,⟨size,c⟩,yes,no⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.TypedArrayResize
