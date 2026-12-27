import Test262ClassScheduleSyntax

/-!
A complete sequence of Script declarations and checks. Every
verifyProperty call supplies all three attributes and a separate value.
A direct hasOwnProperty invocation is distinguished from a borrowed one.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSchedule
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Classes.Fields (Scalar)
open ClassStatic (blank)

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine literal)
open ClassDefault.Read (natural same)
open ObjectBox.Read (assertionEnd)

def fresh (t : Tokens) : Option (String × Tokens) := wordOf ["var","let"] t

def binding (t : Tokens) : Option (Action × Tokens) := do
  let intro := fresh t
  let (x,t) ← variableName ((intro.map Prod.snd).getD t)
  let (v,t) ← literal (← take [.eq] t)
  return (.store intro.isSome x v,← take [.semi] t)

def construct (t : Tokens) : Option (Action × Tokens) := do
  let (_,t) ← fresh t
  let (dest,t) ← instanceName t
  let (owner,t) ← name (← take [.eq,.word "new"] t)
  return (.make dest owner,← take [.lp,.rp,.semi] t)

def parent (t : Tokens) : Option (Action × Tokens) := do
  let t ← take [.word "class",.word "Super",.lc,.word "set",.word "f",.lp,.word "v",.rp,
    .lc,.word "throw"] t
  sameLine t
  return (.parent,← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc] t)

def attrs : List String → Tokens → Option Tokens
  | [],t => take [.rc,.rp,.semi] ((take [.comma] t).getD t)
  | x::xs,t => do
    let t ← take [.comma,.word x,.colon,.word "true"] t
    attrs xs t

def attributes (t : Tokens) :=
  attrs ["enumerable","configurable","writable"] t <|>
  attrs ["enumerable","writable","configurable"] t <|>
  attrs ["configurable","enumerable","writable"] t <|>
  attrs ["configurable","writable","enumerable"] t

def verify (t : Tokens) : Option (Action × Tokens) := do
  let (owner,t) ← target (← take [.word "verifyProperty",.lp] t)
  let (name,t) ← text (← take [.comma] t)
  let (value,t) ← scalar (← take [.comma,.lc,.word "value",.colon] t)
  return (.verify ⟨owner,name,value⟩,← attributes t)

def own (t : Tokens) : Option (Bool × String × Text × Tokens) := do
  if let some t := take [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
      .dot,.word "call",.lp] t then
    let (x,t) ← target t
    let (k,t) ← text (← take [.comma] t)
    return (true,x,k,← take [.rp] t)
  let (x,t) ← target t
  let (k,t) ← text (← take [.dot,.word "hasOwnProperty",.lp] t)
  return (false,x,k,← take [.rp] t)

def assertion (t : Tokens) : Option (Action × Tokens) := do
  let t ← same t
  if let some (x,t) := variableName t then
    let (v,t) ← literal (← take [.comma] t)
    return (.same x v,← assertionEnd t)
  let (borrowed,owner,name,t) ← own t
  let (present,t) ← boolean (← take [.comma] t)
  return (.own borrowed owner name present,← assertionEnd t)

def action (t : Tokens) :=
  binding t <|> parent t <|> definition t <|> construct t <|> verify t <|> assertion t

def actions : Nat → Tokens → Option (List Action)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (a,t) ← action t
    return a::(← actions n t)

def ordinary (t : Tokens) : Option Program := do
  let xs ← actions 32 t
  guard (xs.any Action.declares && xs.any Action.observes)
  return .ordinary xs

def raiseBody (t : Tokens) : Option Tokens := do
  let t ← take [.lp,.rp,.lc,.word "throw"] t
  sameLine t
  take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] t

def caught := take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
  .word "function",.lp,.rp,.lc]

def abrupt (t : Tokens) : Option Program := do
  let (start,t) ← natural (← take [.word "var",.word "x",.eq] t)
  let (step,t) ← natural (← take [.semi,.word "function",.word "fn1",.lp,.rp,.lc,
    .word "x",.word "+="] t)
  let t ← raiseBody (← take [.semi,.rc,.word "function",.word "fn2"] t)
  let (id,expression,t) ← classHead t
  guard (id = "C")
  let t ← take [.lc,.word "x",.eq,.word "fn1",.lp,.rp,.semi,
    .word "y",.eq,.word "fn2",.lp,.rp,.semi,.word "z",.eq,.word "fn1",.lp,.rp,.semi,.rc] t
  let t ← caught (← endClass expression t)
  let t ← assertionEnd (← take [.word "new",.word "C",.lp,.rp,.semi,.rc] t)
  let (want,t) ← natural (← take [.word "x",.comma] (← same t))
  let [] ← assertionEnd t | none
  return .abrupt ⟨start,step,expression,want⟩

def nameError (t : Tokens) : Option (NameError × Tokens) := do
  let t ← take [.word "class",.word "C",.lc] (← caught t)
  let stat := take [.word "static"] t
  let (write,t) ← boolean (← take [.lb,.word "abruptCompletion",.lp,.rp,.rb,.semi,
    .lb,.word "neverExecuted",.eq] (stat.getD t))
  let t ← assertionEnd (← take [.rb,.semi,.rc,.rc] t)
  let (seen,t) ← boolean (← take [.word "neverExecuted",.comma] (← same t))
  return (⟨stat.isSome,write,seen⟩,← assertionEnd t)

def errors (t : Tokens) : Option Program := do
  let t ← raiseBody (← take [.word "function",.word "abruptCompletion"] t)
  let (start,t) ← boolean (← take [.word "let",.word "neverExecuted",.eq] t)
  let (a,t) ← nameError (← take [.semi] t)
  let (b,[]) ← nameError t | none
  return .name start a b

end Read

def parse (t : Tokens) := Read.errors t <|> Read.abrupt t <|> Read.ordinary t
end JsProof.Test262.ClassSchedule
