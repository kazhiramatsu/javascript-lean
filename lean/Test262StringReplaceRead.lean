import Test262StringReplaceRun
import Test262StringLiteralScan

/-! Direct String calls with primitive operands. Mutable bindings may
be reassigned only after declaration. Each assigned call is observed
immediately, through the same binding. Newlines support ASI after a
call when the next statement starts with an identifier. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringReplace
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope)
open BoxedMethod.Parser (literal)
open BigIntMethod.Parser (close)

def atom (env : Scope) : Reader Atom := fun ts => do
  if let some (d,tail) := literal ts then return (.value d,tail)
  let .word localName :: tail := ts | none
  guard (env.values.contains localName)
  return (.read localName,tail)

def operands (env : Scope) : Reader (Atom × Atom)
  | .rp :: rest => some ((.value .undef,.value .undef),rest)
  | ts => do
    let (q,tail) ← atom env ts
    match tail with
    | .rp :: rest => return ((q,.value .undef),rest)
    | .comma :: xs =>
      let (t,.rp :: rest) ← atom env xs | none
      return ((q,t),rest)
    | _ => none

def application (env : Scope) : Reader Application := fun ts => do
  let (r,.dot :: .word name :: .lp :: xs) ← atom env ts | none
  match r with
  | .value (.text _) | .read _ =>
    let m ← method name
    let ((q,t),tail) ← operands env xs
    return (⟨m,r,q,t⟩,tail)
  | _ => none

def observed (env : Scope) (target : String) : Reader Statement := fun ts => do
  let (a,.semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word name :: .comma :: .text want :: rest) ← application env ts | none
  guard (name = target)
  return (.observe name a want,← close none rest)

def statement (env : Scope) : Reader (Scope × Statement)
  | .word "var" :: .word name :: .semi :: xs => do
    guard (env.safe name)
    return ((env.bind name true,.bind name .undef),xs)
  | .word kw :: .word name :: .gt :: xs => do
    guard (env.safe name ∧ (kw = "var" ∨ kw = "const" ∨ kw = "let"))
    let next := env.bind name (kw != "const")
    if let some (d,.semi :: tail) := literal xs then
      return ((next,.bind name d),tail)
    let (s,tail) ← observed env name xs
    return ((next,s),tail)
  | .word name :: .gt :: xs => do
    guard (env.mutableNames.contains name)
    let (s,tail) ← observed env name xs
    return ((env,s),tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (a,.comma :: .text want :: tail) ← application env xs | none
    return ((env,.direct a want),← close none tail)
  | _ => none

def statements : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,xs => do
    let ((next,s),tail) ← statement env xs
    return s :: (← statements n next tail)

def kinds (closed : Bool) : Lex.Tokens → Tokens
  | [] => []
  | t :: ts =>
    let ends := match t.kind with | .rp => true | _ => false
    let starts := match t.kind with | .word _ => true | _ => false
    let rest := t.kind :: kinds ends ts
    if closed && t.line && starts then .semi :: rest else rest

end Parser

def parse (ts : Lex.Tokens) := Parser.statements ts.length {} (Parser.kinds false ts)

end JsProof.Test262.StringReplace
