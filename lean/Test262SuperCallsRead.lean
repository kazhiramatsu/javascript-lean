import Test262SuperCallsSyntax

/-!
Read the list and all observations of a reflective invocation or a
foreign newTarget. Arguments for the child and its parent are disjoint.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperErrors (Expected)
open JsProof.Test262.Runtime (Lexeme)

namespace Read
open ProtoRealm.Read (take word)
open ObjectBox.Read (assertionEnd)

def triple : Tokens → Option (Triple × Tokens)
  | ⟨.number x,_⟩::⟨.comma,_⟩::⟨.number y,_⟩::⟨.comma,_⟩::⟨.number z,_⟩::t =>
    some (⟨x,y,z⟩,t)
  | _ => none

def slot (prop : List Lexeme) (t : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number expected,_⟩::t ← take ([.word "assert",.dot,.word "sameValue",.lp,
    .word "args"] ++ prop ++ [.comma]) t | none
  return (expected,← assertionEnd t)

def reflect (target : String) := take [.word "Reflect",.dot,.word "construct",.lp,.word target,
  .comma,.lb]

def forward (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "expectedNewTarget",.eq,.word "function",.lp,.rp,.lc,.rc,.semi,
    .word "var",.word "thisValue",.comma,.word "instance",.comma,.word "args",.comma,
    .word "actualNewTarget",.semi] t
  let t ← take [.word "thisValue",.eq,.word "this",.semi,.word "args",.eq,.word "arguments",
    .semi,.word "actualNewTarget",.eq,.word "new",.dot,.word "target",.semi,.rc] (← parent t)
  let (passed,t) ← triple (← take [.word "super",.lp] (← start "Child" "Parent" t))
  let t ← take [.word "instance",.eq] (← finish (← take [.rp,.semi] t))
  let (outer,t) ← triple (← reflect "Child" t)
  let t ← same "thisValue" "instance" (← take [.rb,.comma,.word "expectedNewTarget",.rp,.semi] t)
  let (len,t) ← slot [.dot,.word "length"] t
  let (a,t) ← slot [.lb,.number 0,.rb] t
  let (b,t) ← slot [.lb,.number 1,.rb] t
  let (c,t) ← slot [.lb,.number 2,.rb] t
  let [] ← same "actualNewTarget" "expectedNewTarget" t | none
  return .forward ⟨passed,outer,len,⟨a,b,c⟩⟩

def foreign (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "other",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
    .dot,.word "global",.semi,.word "var",.word "C",.eq,.word "new",.word "other",.dot,
    .word "Function",.lp,.rp,.semi,.word "C",.dot,.word "prototype",.eq,.word "null",.semi] t
  let t ← take [.word "class",.word "B",.word "extends",.word "function",.lp,.rp,.lc,.rc,
    .lc,.word "constructor",.lp,.rp,.lc] t
  let t ← reflect "B" (← take [.word "var",.word "b",.eq] (← finish (← call t)))
  let t ← take [.rb,.comma,.word "C",.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "Object",.dot,.word "getPrototypeOf",.lp,.word "b",.rp,.comma] t
  let (expected,t) := match take [.word "other",.dot] t with
    | some rest => (ProtoRealm.Origin.foreign,rest)
    | none => (.current,t)
  let [] ← assertionEnd (← take [.word "Object",.dot,.word "prototype"] t) | none
  return .otherRealm expected

end Read

def parse (t : Tokens) := Read.identity true t <|> Read.identity false t <|>
  Read.custom t <|> Read.double t <|> Read.invalid t <|> Read.forward t <|> Read.foreign t
end JsProof.Test262.SuperCalls
