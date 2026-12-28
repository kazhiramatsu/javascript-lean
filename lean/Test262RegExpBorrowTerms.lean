import Test262RegExpBorrowRun

/-! Only non-RegExp subjects are admitted. A method installed at
Object.prototype is invoked with the primitive base. A hoisted function
requires an actual trailing declaration with the same name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpBorrow.Parser
open TypedArrayBrands (Reader Tokens)
open RegExpCursor (Method method)
open RegExpWord.Parser (fresh)
open BoxedMethod.Parser (family literal)

structure Binding where
  name : String
  subject : Subject
  method : Method

def subject : Reader Subject
  | .word "Math" :: .semi :: xs => some (.math,xs)
  | .word "new" :: .word "Object" :: .semi :: xs
  | .word "new" :: .word "Object" :: .lp :: .rp :: .semi :: xs => some (.ordinary,xs)
  | .word "new" :: .word name :: .lp :: tail => do
    let f ← family name
    let (d,.rp :: .semi :: xs) ← literal tail | none
    guard (f.accepts d)
    return (.boxed d,xs)
  | ts => do
    let (d,.semi :: xs) ← literal ts | none
    guard (StringScripts.wrapperPrototype (.primitive d)).isSome
    return (.primitive d,xs)

def builtin : Reader Method
  | .word "RegExp" :: .dot :: .word "prototype" :: .dot :: .word name :: .semi :: xs => do
    return (← method name,xs)
  | _ => none

def write (name : String) (x : Subject) : Reader Binding
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word prop :: .gt :: xs => do
    let .primitive _ := x | none
    let (m,tail) ← builtin xs
    guard (method prop = some m)
    return (⟨name,x,m⟩,tail)
  | .word ref :: .dot :: .word prop :: .gt :: xs => do
    if let .primitive _ := x then none
    let (m,tail) ← builtin xs
    guard (ref = name ∧ method prop = some m)
    return (⟨name,x,m⟩,tail)
  | _ => none

def detached (name : String) (xs : Tokens) : Option (Binding × Tokens) := do
  let (m,tail) ← builtin xs
  return (⟨name,.detached,m⟩,tail)

def receiver (name : String) (xs : Tokens) : Option (Binding × Tokens) := do
  let (x,tail) ← subject xs
  write name x tail

def declaration : Reader Binding
  | .word "var" :: .word name :: .gt :: tail => do
    guard (fresh [] name)
    detached name tail <|> receiver name tail
  | .word name :: tail => do
    guard (fresh [] name)
    write name .hoisted (.word name :: tail)
  | _ => none

def finish (b : Binding) (tail : Tokens) : Bool :=
  match b.subject,tail with
  | .hoisted,[.word "function",.word name,.lp,.rp,.lc,.rc,.semi]
  | .hoisted,[.word "function",.word name,.lp,.rp,.lc,.rc] => decide (b.name = name)
  | .hoisted,_ => false
  | _,[] => true
  | _,_ => false

end JsProof.Test262.RegExpBorrow.Parser
