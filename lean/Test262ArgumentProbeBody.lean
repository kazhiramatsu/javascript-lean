import Test262ArgumentProbeSyntax

/-! Read a single ordinary function body. The only free variable
in a stored value is a preceding Script-level constant, whose name
cannot collide with either function or the result binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentProbes.Read
open Objects DescriptorScripts

open DescriptorScripts.Parser

abbrev Saved := Option (String × Scalar)

def validName (saved : Saved) (name : String) : Bool :=
  localName name && saved.all (fun b => b.1 != name)

def getSlot : Reader Slot
  | .word "callee" :: xs => some (.callee,xs)
  | .word "length" :: xs => some (.size,xs)
  | _ => none

def quotedSlot : Reader Slot
  | .text s :: xs =>
    if s == Assignments.ascii "callee" then some (.callee,xs)
    else if s == Assignments.ascii "length" then some (.size,xs)
    else none
  | _ => none

def constant (saved : Saved) (ts : Tokens) : Option (Scalar × Tokens) := do
  if let (some (name,v),.word id :: more) := (saved,ts) then
    if name == id then return (v,more)
  SearchScripts.Parser.scalar ts

private def returned : Reader Operation
  | .word "arguments" :: .semi :: .rc :: more => some (.escape,more)
  | .word "arguments" :: .dot :: .word "constructor" :: .dot :: .word "prototype" ::
    .semi :: .rc :: more => some (.constructorPrototype,more)
  | .word "arguments" :: .dot :: .word "hasOwnProperty" :: .lp :: more => do
    let (slot,.rp :: .semi :: .rc :: tail) ← quotedSlot more | none
    return (.own slot,tail)
  | .word "arguments" :: .dot :: more => do
    let (slot,.semi :: .rc :: tail) ← getSlot more | none
    return (.read slot,tail)
  | .lp :: .word "delete" :: .word "arguments" :: .dot :: more => do
    let (slot,.rp :: .semi :: .rc :: tail) ← getSlot more | none
    return (.erase slot,tail)
  | _ => none

private def enumerated (name : String) : Reader Operation
  | .word "if" :: .lp :: .word x :: .gt :: .gt :: .gt :: ts => do
    guard (localName name && name == x)
    let (slot,.rp :: .lc :: .word "return" :: .word "false" :: .semi :: .rc ::
      .rc :: tail) ← quotedSlot ts | none
    let .word "return" :: .word "true" :: .semi :: .rc :: rest := tail | none
    return (.hidden slot,rest)
  | _ => none

def operation (saved : Saved) : Reader Operation
  | .word "return" :: ts => returned ts
  | .word "for" :: .lp :: .word "var" :: .word name :: .word "in" :: .word "arguments" ::
    .rp :: .lc :: ts => enumerated name ts
  | .word "arguments" :: .dot :: ts => do
    let (slot,.gt :: more) ← getSlot ts | none
    let (v,.semi :: .word "return" :: .word "arguments" :: .semi :: .rc :: rest) ←
      constant saved more | none
    return (.replace slot v,rest)
  | _ => none

-- Automatic semicolon insertion is valid after an anonymous function
-- expression followed by an independent try on the next line.
def tokens : Lex.Tokens → Tokens
  | ⟨.rc,_,_⟩ :: ⟨.word x,_,true⟩ :: xs =>
    if x == "try" then .rc :: .semi :: .word x :: tokens xs
    else .rc :: .word x :: tokens xs
  | x :: xs => x.kind :: tokens xs
  | [] => []

def failBlock : Tokens → Option Tokens
  | .lc :: .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ ::
    .rp :: .semi :: .rc :: xs => some xs
  | _ => none

def catchBlock : Tokens → Option Tokens
  | .rc :: .word "catch" :: .lp :: .word id :: .rp :: rest => do
    guard (localName id)
    failBlock rest
  | _ => none

def argumentsOf (fn : String) : Reader (List Scalar)
  | .word name :: .lp :: xs => do
    guard (name == fn)
    actualList xs.length xs
  | _ => none

end JsProof.Test262.ArgumentProbes.Read
