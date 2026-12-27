import Test262TypedArrayDeleteSyntax

/-! Property references are syntactically bound to the local view.
Contiguous decimal fractions use the same binary64 conversion and
Number::toString as ordinary numeric bracket expressions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 17000

namespace JsProof.Test262.TypedArrayDelete.Parser
open Objects
open TypedArrayBrands (Reader Tokens)
open TypedArrayOrdinary (Reference)
open TypedArrayOrdinary.Parser (Scope argument target message)

def reference (s : Scope) : Reader Reference
  | .word "delete" :: .word name :: .lb :: .fraction c e :: .rb :: tail => do
    guard (name == s.view)
    let number ← Decimal.ofParts false c e
    return (.fixed (.string (← NumberText.render number)),tail)
  | .word "delete" :: .word name :: .lb :: .sign true :: .fraction c e :: .rb :: tail => do
    guard (name == s.view)
    let number ← Decimal.ofParts true c e
    return (.fixed (.string (← NumberText.render number)),tail)
  | .word "delete" :: xs => do
    let ((false,ref),tail) ← target s xs | none
    return (ref,tail)
  | _ => none

def assertion (s : Scope) : Reader Instruction
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (ref,.comma :: .word expected :: rest) ← reference s xs | none
    guard (expected == "true" || expected == "false")
    return (.delete ref (.normal (expected == "true")),← message s rest)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma :: xs => do
    let body ← TypedArrayOrdinary.Parser.closure xs
    let (ref,.semi :: .rc :: .rp :: .semi :: tail) ← reference s body | none
    return (.delete ref .typeError,tail)
  | _ => none

def change (s : Scope) : Reader Edit
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word receiver ::
    .comma :: .word key :: .comma :: .lc :: .word "get" :: .lp :: .rp :: .lc ::
    .word "return" :: .word value :: .semi :: .rc :: .rc :: .rp :: .semi :: tail => do
    guard (s.view == receiver && s.keyName == some key && value == key)
    return (.getterKey,tail)
  | .word "Object" :: xs => do
    let (a,tail) ← TypedArrayOrdinary.Parser.define s (.word "Object" :: xs)
    return (.fixed a,tail)
  | .word "delete" :: xs => do
    let (a,tail) ← TypedArrayOrdinary.Parser.instruction s (.word "delete" :: xs)
    return (.fixed a,tail)
  | xs => do
    if let some ((parent,.formal),.gt :: .word name :: .semi :: tail) := target s xs then
      if s.keyName == some name then return (.assignKey parent,tail)
    let (a,tail) ← TypedArrayOrdinary.Parser.assignment s xs
    return (.fixed a,tail)

def body (s : Scope) : Nat → Reader (List Instruction)
  | 0,_ => none
  | _+1,.rc :: tail => some ([],tail)
  | n+1,.word "assert" :: xs => do
    let (cmd,rest) ← assertion s (.word "assert" :: xs)
    let (cmds,tail) ← body s n rest
    return (cmd :: cmds,tail)
  | n+1,xs => do
    let (edit,rest) ← change s xs
    let (cmds,tail) ← body s n rest
    return (.change edit :: cmds,tail)

def observes : Instruction → Bool
  | .delete .. => true
  | _ => false

end JsProof.Test262.TypedArrayDelete.Parser
