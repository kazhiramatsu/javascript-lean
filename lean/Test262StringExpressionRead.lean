import Test262StringExpressionRun
import Test262StringLiteralScan

/-! Precedence in closed String expressions. A direct method receiver
is a literal, name or parenthesized sum, followed by any number of
slice or substring calls. Only the plus operator combines strings.
It associates to the left and every binding must precede its use. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.StringExpression
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open Objects.Strings (Segment)
open Objects.Strings.Composition (Range Term)
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope)
open BigIntMethod.Parser (close)
open BoxedMethod.Parser (literal)

def atom (env : Scope) : Reader Term
  | .text units :: xs => some (.literal units,xs)
  | .word id :: xs => do
    guard (env.values.contains id)
    return (.localText id,xs)
  | _ => none

def range (m : Segment) : Reader Range := fun ts => do
  let (.number n,rest) ← literal ts | none
  match rest with
  | .rp :: xs => return (⟨m,n,none⟩,xs)
  | .comma :: xs =>
    let (.number v,.rp :: tail) ← literal xs | none
    return (⟨m,n,some v⟩,tail)
  | _ => none

def segments (x : Term) : Nat → Reader Term
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .dot :: .word name :: .lp :: rest := ts then
      if let some (.span m) := StringPosition.library.method name then
        let (r,tail) ← range m rest
        return ← segments (.part x r) n tail
    return (x,ts)

def piece (env : Scope) : Reader Term := fun ts => do
  let (x,tail) ← atom env ts
  segments x ts.length tail

def plus (env : Scope) (x : Term) : Nat → Reader Term
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .sign false :: rest := ts then
      let (other,tail) ← piece env rest
      return ← plus env (.plus x other) n tail
    return (x,ts)

def sum (env : Scope) : Reader Term := fun ts => do
  let (x,tail) ← piece env ts
  plus env x ts.length tail

def base (env : Scope) : Reader Term
  | .lp :: xs => do
    let (x,.rp :: tail) ← sum env xs | none
    segments x xs.length tail
  | ts => piece env ts

def expected (env : Scope) : Reader Expected
  | .word "true" :: xs => some (.value true,xs)
  | .word "false" :: xs => some (.value false,xs)
  | ts => do
    let (x,tail) ← sum env ts
    return (.string x,tail)

def reference (env : Scope) := StringScripts.Parser.reference StringForm.library env

def method (env : Scope) : Reader (String × Term) := fun ts => do
  if let some (name,.dot :: .word "call" :: .lp :: args) := reference env ts then
    let (x,.rp :: rest) ← sum env args | none
    return ((name,x),rest)
  let (x,.dot :: .word name :: .lp :: .rp :: rest) ← base env ts | none
  let _ ← StringForm.library.method name
  return ((name,x),rest)

def same (env : Scope) : Reader Statement
  | .word "typeof" :: xs => do
    let (name,.comma :: .text s :: tail) ← reference env xs | none
    return (.kind name s,← close none tail)
  | ts => do
    let ((name,x),.comma :: more) ← method env ts | none
    let (want,tail) ← expected env more
    return (.same name x want,← close none tail)

def statement (env : Scope) : Reader (Scope × Statement)
  | .word kw :: .word id :: .gt :: xs => do
    guard (env.safe id ∧ (kw = "var" ∨ kw = "let" ∨ kw = "const"))
    if let some (m,.semi :: tail) := reference env xs then
      return (({env with aliases := (id,m) :: env.aliases},.capture id m),tail)
    let (x,.semi :: tail) ← sum env xs | none
    return ((env.bind id false,.localText id x),tail)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (s,rest) ← same env xs
    return ((env,s),rest)
  | _ => none

def statements : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,xs => do
    let ((next,s),tail) ← statement env xs
    return s :: (← statements n next tail)

end Parser

def parse (ts : Lex.Tokens) := Parser.statements ts.length {} (StringForm.kinds false ts)

end JsProof.Test262.StringExpression
