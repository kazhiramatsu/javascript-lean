import Test262BoundInvocationRun

/-! A small expression grammar with the usual precedence of +, ===
and &&. Parameter and variable names are Script identifiers outside
the built-in, harness and arguments bindings. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundInvocation
open JsProof.Test262.Runtime (Lexeme Tokens)
open Values (Datum Text)

abbrev Input := List Lexeme
abbrev Reader (α : Type) := Input → Option (α × Input)

def identifier (s : String) := Realm.scriptIdentifier s && s != "arguments" && s != "eval"

def distinct : List String → Bool
  | [] => true
  | x :: rest => identifier x && !rest.contains x && distinct rest

def scalar : Reader Datum
  | .word "true" :: ts => some (.flag true,ts)
  | .word "false" :: ts => some (.flag false,ts)
  | .word "null" :: ts => some (.null,ts)
  | .word "undefined" :: ts => some (.undef,ts)
  | .number n :: ts => some (.number (.ofNat n),ts)
  | .str s :: ts => some (.text s,ts)
  | _ => none

def paramOrLiteral (ts : Input) : Option (Atom × Input) := do
  if let some (d,more) := scalar ts then return (.constant d,more)
  let .word x :: rest := ts | none
  guard (identifier x)
  return (.binding x,rest)

def atom : Reader Atom
  | .word "this" :: .dot :: .word name :: rest => do
    let k := Assignments.ascii name
    guard (ordinary k)
    return (.property k,rest)
  | .word "this" :: rest => some (.receiver,rest)
  | .word "arguments" :: .dot :: .word "length" :: rest => some (.count,rest)
  | .word "arguments" :: .lb :: .number n :: .rb :: rest => do
    guard (n ≤ 128)
    return (.argument n,rest)
  | .word "typeof" :: .word x :: rest => do
    guard (identifier x)
    return (.typeOf x,rest)
  | .word "Object" :: .dot :: .word "prototype" :: .dot :: .word "toString" ::
    .dot :: .word "call" :: .lp :: .word "this" :: .rp :: rest => some (.tag,rest)
  | ts => paramOrLiteral ts

def sums (left : Term) : Nat → Reader Term
  | 0,_ => none
  | n+1,.plus :: rest => do
    let (v,tail) ← atom rest
    sums (.append left (.leaf v)) n tail
  | _+1,ts => some (left,ts)

def sum (ts : Input) : Option (Term × Input) := do
  let (first,rest) ← atom ts
  sums (.leaf first) (rest.length + 1) rest

def comparison (ts : Input) : Option (Term × Input) := do
  let (v,tail) ← sum ts
  if let .same :: xs := tail then
    let (other,rest) ← sum xs
    return (.equal v other,rest)
  return (v,tail)

def conjunction (left : Term) : Nat → Reader Term
  | 0,_ => none
  | n+1,.both :: more => do
    let (v,tail) ← comparison more
    conjunction (.both left v) n tail
  | _+1,ts => some (left,ts)

def term (ts : Input) : Option (Term × Input) := do
  let (v,tail) ← comparison ts
  conjunction v (tail.length + 1) tail

def safeReturn : Tokens → Bool
  | ⟨.word "return",_⟩ :: ⟨_,true⟩ :: _ => false
  | _ :: rest => safeReturn rest
  | [] => true

theorem return_gap (line : Bool) (next : Lexeme) (rest : Tokens) :
    safeReturn (⟨.word "return",line⟩ :: ⟨next,true⟩ :: rest) = false := rfl

end JsProof.Test262.BoundInvocation
