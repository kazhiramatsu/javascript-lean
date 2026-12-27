import Test262StringCallObserve

/-! Fresh Script bindings, optional hoisted var and method assignments.
The terminal uninitialized var, when present, is bound before the first
statement. Every other name must already be available when read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringCalls
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope)

def target (env : Scope) : Reader Target
  | .word "Number" :: .dot :: .word "prototype" :: xs => some (.numberPrototype,xs)
  | .word name :: xs => do
    guard (env.values.contains name)
    return (.binding name,xs)
  | _ => none

def transfer (env : Scope) : Reader Statement := fun ts => do
  let (dest,.dot :: .word destName :: .gt :: .word "String" :: .dot :: .word "prototype" ::
    .dot :: .word name :: .semi :: rest) ← target env ts | none
  guard (destName = name)
  return (.transfer dest (← Method.resolve name),rest)

def stmt (env : Scope) : Reader (Scope × Statement)
  | .word "var" :: .word name :: .gt :: xs => do
    guard (env.safe name)
    let (init,.semi :: tail) ← input env xs | none
    return ((env.bind name false,.bind name init),tail)
  | .word "var" :: .word name :: .semi :: xs => do
    guard (env.safe name)
    return ((env.bind name false,.bind name (.plain undef)),xs)
  | ts => do
    if let some (x,tail) := transfer env ts then return ((env,x),tail)
    let (test,tail) ← observe env ts
    return ((env,.observe test),tail)

def statements : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,.semi :: xs => statements n env xs
  | n+1,env,xs => do
    let ((next,s),tail) ← stmt env xs
    return s :: (← statements n next tail)

def withHoist (n : Nat) (xs : Tokens) : Option Program := do
  match xs.reverse with
  | .semi :: .word name :: .word "var" :: rest =>
    guard (Realm.scriptIdentifier name)
    let p ← statements n {values := [name]} rest.reverse
    return .bind name (.plain undef) :: p
  | _ => statements n {} xs

def kinds (closed : Bool) : Lex.Tokens → Tokens
  | [] => []
  | t :: ts =>
    let ends := match t.kind with | .rc | .rp => true | _ => false
    let starts := match t.kind with | .word _ => true | _ => false
    let rest := t.kind :: kinds ends ts
    if closed && t.line && starts then .semi :: rest else rest

end Parser

def parse (ts : Lex.Tokens) := Parser.withHoist ts.length (Parser.kinds false ts)

end JsProof.Test262.StringCalls
