import Test262WithScopeSyntax

/-!
Simple identifiers and literal function-valued properties. The global
functions and constants in scope are identifier references. A property
in a with object can intercept even NaN, Infinity and eval.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def builtin : String → Option V
  | "undefined" => some .undef
  | "NaN" => some (.primitive (.number .nan))
  | "Infinity" => some (.primitive (.number .posInfinity))
  | "parseInt" => some (.object 1)
  | "eval" => some (.object 2)
  | "parseFloat" => some (.object 3)
  | "isNaN" => some (.object 4)
  | "isFinite" => some (.object 5)
  | _ => none

namespace Read
open ProtoRealm.Read (Reader take name word)
open ProxyOrigin.Read (sameLine)

def expect (k : Runtime.Lexeme) : Tokens → Option Tokens
  | [] => none
  | t::ts => if t.lexeme = k then some ts else none

-- A restricted ASI site may end before a closing brace, at EOF, or
-- before a new statement beginning with a word on a later line. No
-- insertion before '(' or another expression continuation is allowed.
def finish : Tokens → Option Tokens
  | [] => some []
  | ⟨.semi,_⟩::rest => some rest
  | t::ts => do
    match t.lexeme with
    | .rc => return t::ts
    | .word x =>
      guard (t.line && x != "in" && x != "instanceof" && x != "--" && x != "!==")
      return t::ts
    | _ => none

def reference (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word ts
  guard (Realm.scriptIdentifier x || (builtin x).isSome)
  return (x,t)

def scalar : Reader V
  | ⟨.str t,_⟩::ts => some (.primitive (.text t),ts)
  | ⟨.number n,_⟩::ts => some (num n,ts)
  | ⟨.minus,_⟩::⟨.number n,_⟩::ts => some (.primitive (.number (Number.ofNat n).negate),ts)
  | ⟨.word "null",_⟩::ts => some (.primitive .null,ts)
  | ⟨.word "true",_⟩::ts => some (flag true,ts)
  | ⟨.word "false",_⟩::ts => some (flag false,ts)
  | _ => none

def atom (ts : Tokens) : Option (Atom × Tokens) := do
  if let some (v,t) := scalar ts then return (.literal v,t)
  if let some t := take [.word "this",.dot] ts then
    let (k,t) ← reference t
    return (.self k,t)
  let (x,t) ← reference ts
  if let some rest := expect .dot t then
    let (k,t) ← reference rest
    return (.field x k,t)
  return (.name x,t)

def place (ts : Tokens) : Option (Place × Tokens) := do
  if let some t := take [.word "this",.dot] ts then
    let (k,t) ← name t
    return (.self k,t)
  let (x,t) ← name ts
  return (.name x,t)

def condition (ts : Tokens) : Option (Condition × Tokens) := do
  let neg := take [.bang,.lp] ts
  let (a,t) ← atom (neg.getD ts)
  let (equal,t) ← match t with
    | ⟨.same,_⟩::more => some (true,more)
    | ⟨.word "!==",_⟩::more => some (false,more)
    | _ => none
  let (b,t) ← atom t
  let t ← if neg.isSome then expect .rp t else some t
  return (⟨a,b,equal != neg.isSome⟩,← expect .rp t)

def entry (ts : Tokens) : Option ((String × Entry) × Tokens) := do
  let (x,t) ← word ts
  guard (Realm.scriptIdentifier x || (builtin x).isSome || x == "valueOf")
  let t ← expect .colon t
  if let some rest := take [.word "function",.lp,.rp,.lc,.word "return"] t then
    sameLine rest
    let (v,rest) ← scalar rest
    return ((x,.method v),← expect .rc (← finish rest))
  let (v,t) ← scalar t
  return ((x,.data v),t)

def fields : Nat → Literal → Reader Literal
  | 0,_,_ => none
  | n+1,acc,ts => do
    if let some t := expect .rc ts then return (acc,t)
    let (e,t) ← entry ts
    guard (!(acc.any fun f => f.1 == e.1))
    let next := acc ++ [e]
    if let some rest := expect .rc t then return (next,rest)
    fields n next (← expect .comma t)

def rhs (ts : Tokens) : Option (Right × Tokens) := do
  if let some t := expect .lc ts then
    let (f,t) ← fields 20 [] t
    return (.literal f,t)
  if let some t := expect (.word "delete") ts then
    let (x,t) ← name t
    return (.remove x,t)
  let (v,t) ← atom ts
  return (.atom v,t)
end Read
end JsProof.Test262.WithScope
