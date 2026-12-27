import Test262DataViewHelpersRead

/-! Read complete own data descriptors with four literal fields.
Distinct keys and a fresh setup prevent ambiguous effects. The
stricter descriptor domain applies only to the actual definition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.DataViewHelpers
open TypedArrayBrands

namespace Parser

private structure Fields where
  text : Option Values.Text := none
  writable : Option Bool := none
  configurable : Option Bool := none
  enumerable : Option Bool := none

private def put (f : Fields) (key : String) (v : Lex.Kind) : Option Fields := do
  match key with
  | "value" =>
    guard f.text.isNone
    let .text text := v | none
    return {f with text := some text}
  | "writable" =>
    guard f.writable.isNone
    return {f with writable := some (← boolean v)}
  | "configurable" =>
    guard f.configurable.isNone
    return {f with configurable := some (← boolean v)}
  | "enumerable" =>
    guard f.enumerable.isNone
    return {f with enumerable := some (← boolean v)}
  | _ => none

private def fields : Nat → Fields → Reader Data
  | 0, f, .rc :: xs => do
    return (⟨← f.text,← f.writable,← f.enumerable,← f.configurable⟩,xs)
  | n+1, f, .word key :: .colon :: v :: xs => do
    let updated ← put f key v
    match xs with
    | .comma :: rest => fields n updated rest
    | .rc :: _ => fields n updated xs
    | _ => none
  | _,_,_ => none

def data : Reader Data
  | .lc :: xs => fields 4 {} xs
  | _ => none

def view : Reader (String × Setup)
  | .word "var" :: .word name :: .gt :: xs => do
    let ((shared,n),.semi :: .word "var" :: .word obj :: .gt :: .word "new" ::
      .word "DataView" :: .lp :: .word base :: xs) ← buffer xs | none
    guard (distinct [name,obj])
    guard (base = name)
    let (off,xs) ← offset xs
    return ((obj,⟨shared,n,off⟩),xs)
  | _ => none

def extensible (name : String) : Tokens → Option Tokens
  | .word "assert" :: .lp :: .word "Object" :: .dot :: .word "isExtensible" ::
    .lp :: .word obj :: .rp :: xs => do
    guard (name = obj)
    AccessorScripts.Parser.endAssertion xs
  | _ => none

def define (name : String) : Reader Values.Text
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word obj ::
    .comma :: .text key :: .comma :: xs => do
    guard (obj = name)
    return (key,xs)
  | _ => none

def hasOwn (name : String) : Reader Values.Text
  | .word "assert" :: .lp :: .word obj :: .dot :: .word "hasOwnProperty" ::
    .lp :: .text key :: .rp :: xs => do
    guard (obj = name)
    return (key,← AccessorScripts.Parser.endAssertion xs)
  | _ => none

def verify (name : String) : Tokens → Option (Values.Text × Data)
  | .word "verifyProperty" :: .lp :: .word obj :: .comma :: .text key :: .comma :: xs => do
    guard (obj = name)
    let (d,tail) ← data xs
    match tail with
    | [.rp,.semi] | [.rp] => return (key,d)
    | _ => none
  | _ => none

def probe (ts : Tokens) : Option Program := do
  let ((name,s),xs) ← view ts
  let (first,.lc :: .rc :: .rp :: .semi :: xs) ← define name (← extensible name xs) | none
  guard (first ≠ Assignments.ascii "hasOwnProperty")
  let (observed,xs) ← hasOwn name xs
  let (second,xs) ← define name xs
  guard (first ≠ second)
  let (actual,.rp :: .semi :: xs) ← data xs | none
  guard (!actual.enumerable && actual.configurable)
  let (key,expected) ← verify name xs
  return .probe ⟨s,first,observed,second,actual,key,expected⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let xs := ts.map Lex.Token.kind
  if let some p := Parser.constructor xs then return p
  if let some p := Parser.counter xs then return p
  Parser.probe xs

end JsProof.Test262.DataViewHelpers
