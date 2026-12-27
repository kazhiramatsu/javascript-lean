import Test262ObjectBoxExpressions

/-!
Only complete top-level declarations and assertions. Newline termination
is confined to boundaries where the next statement cannot continue the
preceding call. Detached valueOf calls have an undefined this argument.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (name)

def endStatement : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | [] => some []
  | ⟨.word x,true⟩::t =>
    if ["var","function","assert"].contains x then some (⟨.word x,true⟩::t) else none
  | _ => none

def assertionEnd : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => do endStatement (← take [.rp] t)
  | t => do endStatement (← take [.rp] t)

def valueOfCall (t : Tokens) : Option (Term × Tokens) := do
  if let some t := take [.lp,.number 1,.comma,.word "Object",.dot,.word "prototype",
      .dot,.word "valueOf",.rp,.lp,.rp] t then
    return (.literal .undef,t)
  if let some t := take [.word "const"] t then
    let (x,t) ← word t
    guard (identifier x && x != "Object")
    let t ← take [.eq,.word "Object",.dot,.word "prototype",.dot,.word "valueOf",.semi,
      .word x,.lp,.rp] t
    return (.literal .undef,t)
  let (.construct .valueOf input _,t) ← expression 13 t | none
  match input with
  | .literal _ | .binding _ => return (input,t)
  | _ => none

def assertion (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.lp] t then
    let (a,t) ← expression 13 t
    return (.assert a,← assertionEnd t)
  if let some t := take [.dot,.word "throws",.lp,.word "TypeError",.comma,
      .word "function",.lp,.rp,.lc] t then
    let (input,t) ← valueOfCall t
    return (.throws input,← assertionEnd (← take [.semi,.rc] t))
  let (op,t) ← word (← take [.dot] t)
  guard (op == "sameValue" || op == "notSameValue")
  let (a,t) ← expression 13 (← take [.lp] t)
  let (b,t) ← expression 13 (← take [.comma] t)
  return (.same (op == "sameValue") a b,← assertionEnd t)

def command (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "assert"] t then return ← assertion t
  if let some t := take [.word "var"] t then
    let (x,t) ← name t
    if let some t := take [.eq] t then
      let (v,t) ← expression 13 t
      return (.declaration x (some v),← endStatement t)
    return (.declaration x none,← endStatement t)
  if let some t := take [.word "function"] t then
    let (x,t) ← name t
    let (v,t) ← functionBody t
    return (.function x v,(take [.semi] t).getD t)
  let (x,t) ← name t
  let (v,t) ← literal (← take [.dot,.word "push",.lp] t)
  return (.push x v,← endStatement (← take [.rp] t))

def commands : Nat → Reader (List Command)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | fuel+1,t => do
    let (c,t) ← command t
    let (cs,t) ← commands fuel t
    return (c::cs,t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (cs,[]) ← Read.commands (ts.length+1) ts | none
  return ⟨cs⟩
end JsProof.Test262.ObjectBox
