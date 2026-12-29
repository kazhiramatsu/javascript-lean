import Test262IteratorProxyMapLex

/-! The two source forms share the next result and close method body.
The log expression is a reference to the top-level binding. The class
constructor writes this.log, but the close method uses the free variable.
An optional unused Error subclass has no fields or static initialization. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProxyMap
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open Values (Text)
open Objects.Iteration.Helper (Request)

def produce : Reader (Nat × Option Text) := fun ts => do
  let (raised,t) ← match ts with
    | .word "throw" :: .str text :: .semi :: t => some (some text,t)
    | _ => some (none,ts)
  let .number n :: t ← consume [.word "return",.lc,.word "done",.colon,.word "false",
    .comma,.word "value",.colon] t | none
  return ((n,raised),← consume [.rc,.semi,.rc] t)

def leaving : Reader (String × Text) := fun ts => do
  let .word log :: .dot :: .word "push" :: .lp :: .str note :: t ←
    consume [.lp,.word "value",.rp,.lc] ts | none
  guard (BoundInvocation.identifier log && log != "value")
  let tail ← consume [.rp,.semi,.word "return",.lc,.word "done",.colon,.word "true",
    .comma,.word "value",.rc,.semi,.rc] t
  return ((log,note),tail)

structure Source where
  target : Target
  names : List String
  it : String
  factory : String
  log : String
  input : Nat
  nextError : Option Text
  closeText : Text

def beginSource (f : Factory) : Reader String := fun ts => do
  let .word id :: .eq :: t ← consume [.word "const",.word f.log,.eq,.lb,.rb,.semi,.word "const"] ts
    | none
  return (id,t)

def fromLiteral : Reader Source := fun ts => do
  let (f,t) ← factory ts
  let (it,t) ← beginSource f t
  let t ← consume [.word "Object",.dot,.word "setPrototypeOf",.lp,.lc,.word "next",.colon,
    .word "function",.lp,.rp,.lc] t
  let ((n,raised),t) ← produce t
  let ((log,close),t) ← leaving (← consume [.comma,.word "return",.colon,.word "function"] t)
  guard (log == f.log)
  let t ← consume [.comma,.rc,.comma,.word "Iterator",.dot,.word "prototype",.rp,.semi] t
  return (⟨.literal,[],it,f.name,log,n,raised,close⟩,t)

def fromClass : Reader Source := fun ts => do
  let (unused,t) ← match ts with
    | .word "class" :: .word x :: .word "extends" :: .word "Error" :: .lc :: .rc :: rest =>
      some ([x],rest)
    | _ => some ([],ts)
  let .word "class" :: .word cls :: t := t | none
  let .word arg :: t ← consume [.word "extends",.word "Iterator",.lc,.word "constructor",.lp] t
    | none
  guard (BoundInvocation.identifier arg)
  let t ← consume [.rp,.lc,.word "super",.lp,.rp,.semi,.word "this",.dot,.word "log",.eq,
    .word arg,.semi,.rc,.word "next",.lp,.rp,.lc] t
  let ((n,raised),t) ← produce t
  let ((log,close),t) ← leaving (← consume [.word "return"] t)
  let (f,t) ← factory (← consume [.rc] t)
  guard (log == f.log)
  let (it,t) ← beginSource f t
  let t ← consume [.word "new",.word cls,.lp,.word log,.rp,.semi] t
  return (⟨.derived,cls :: unused,it,f.name,log,n,raised,close⟩,t)

def wrapSource (it factory log : String) : Reader String := fun ts => do
  let .word proxyName :: t ← consume [.word "const"] ts | none
  let t ← consume [.eq,.word "new",.word "Proxy",.lp,.word it,.comma,.word factory,.lp,.word log,
    .rp,.rp,.semi] t
  return (proxyName,t)

def mapped (proxyName : String) : Reader (String × Option Text) := fun ts => do
  let .word name :: t ← consume [.word "const"] ts | none
  let .word x :: .arrow :: t ← consume [.eq,.word proxyName,.dot,.word "map",.lp] t | none
  guard (BoundInvocation.identifier x)
  let (raised,t) ← match t with
    | .lc :: .word "throw" :: .str msg :: .semi :: .rc :: rest => some (some msg,rest)
    | .word id :: rest => if id == x then some (none,rest) else none
    | _ => none
  return ((name,raised),← consume [.rp,.semi] t)

def op (name : String) : Reader Request := fun ts => do
  let .word m :: .lp :: .rp :: .semi :: t ← consume [.word name,.dot] ts | none
  match m with
  | "next" => return (.next,t)
  | "return" => return (.leave,t)
  | _ => none

def command (name : String) : Reader Command
  | .word "try" :: .lc :: ts => do
    let (q,t) ← op name ts
    let .word id :: t ← consume [.rc,.word "catch",.lp] t | none
    guard (BoundInvocation.identifier id)
    let .str s :: t ← consume [.rp,.lc,.word "assert",.dot,.word "sameValue",.lp,.word id,
      .comma] t | none
    return (⟨q,some s⟩,← consume [.rc] (← finish t))
  | ts => do
    let (q,t) ← op name ts
    return (⟨q,none⟩,t)

def commands (name : String) : Nat → Reader (List Command)
  | _,.word "assert" :: ts => some ([],.word "assert" :: ts)
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← command name ts
    let (rest,tail) ← commands name n t
    return (q::rest,tail)

end JsProof.Test262.IteratorProxyMap
