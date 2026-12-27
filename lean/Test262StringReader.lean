import Test262StringInputs

/-! The lexical scope distinguishes method aliases from data. Bare
calls on extracted functions cannot be mistaken for method syntax.
An object-literal declaration may end at a line break before assert.
No expression or statement after an assertion is discarded. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringScripts.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)
open BoxedMethod.Parser (literal callback)

def reference (lib : Library M) (env : Scope) : Reader String
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word name :: xs => do
    let _ ← lib.method name
    return (name,xs)
  | .word name :: xs => do return (← env.alias name,xs)
  | _ => none

def endStmt : Tokens → Option Tokens
  | .semi :: xs => some xs
  | [] => some []
  | _ => none

def declaration (lib : Library M) (env : Scope) (kw name : String) :
    Reader (Scope × Statement) := fun ts => do
  guard (env.safe name ∧ (kw = "let" ∨ kw = "const" ∨ kw = "var"))
  if let some (m,tail) := reference lib env ts then
    let next := {env with aliases := (name,m) :: env.aliases}
    return ((next,.capture name m),← endStmt tail)
  let (x,tail) ← argument env ts
  let writable := kw != "const"
  return ((env.bind name writable,.bind name writable x),← endStmt tail)

structure Application where
  name : String
  explicitThis : Bool
  receiver : Argument
  args : List Argument

def Application.observe (x : Application) (expected : Expected) :=
  Statement.invoke x.name x.explicitThis x.receiver x.args expected

def receiver (env : Scope) : Reader Argument
  | .text t :: xs => some (.simple (.atom (.datum (.text t))),xs)
  | .word id :: xs => do
    guard (env.values.contains id)
    return (.name id,xs)
  | .lp :: xs => do
    let (x,.rp :: rest) ← argument env xs | none
    return (x,rest)
  | _ => none

def application (lib : Library M) (env : Scope) : Reader Application := fun ts => do
  if let some (m,tail) := reference lib env ts then
    let .dot :: .word "call" :: .lp :: xs := tail | none
    let (r :: args,rest) ← params env xs.length xs | none
    return (⟨m,true,r,args⟩,rest)
  let (r,.dot :: .word m :: .lp :: xs) ← receiver env ts | none
  let _ ← lib.method m
  let (args,rest) ← params env xs.length xs
  return (⟨m,false,r,args⟩,rest)

def same (lib : Library M) (env : Scope) : Reader Statement
  | .word "typeof" :: xs => do
    let (name,.comma :: .text s :: rest) ← reference lib env xs | none
    return (.typeOf name s,← close none rest)
  | .word id :: .comma :: xs => do
    guard (env.values.contains id)
    let (d,rest) ← literal xs
    return (.read id d,← close none rest)
  | xs => do
    let (app,.comma :: tail) ← application lib env xs | none
    if let some (d,rest) := literal tail then
      return (app.observe (.same d),← close none rest)
    let .word name :: rest := tail | none
    guard (env.values.contains name)
    return (app.observe (.sameName name),← close none rest)

def error : String → Option Expected
  | "TypeError" => some .typeError
  | "Test262Error" => some .harness
  | _ => none

def assertion (lib : Library M) (env : Scope) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => same lib env xs
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word kind :: .comma :: xs => do
    let inside ← callback xs
    let body := match inside with | .word "return" :: rest => rest | _ => inside
    let (app,tail) ← application lib env body
    return (app.observe (← error kind),← close none (← blockEnd tail))
  | .word "assert" :: .lp :: xs => do
    let (app,tail) ← application lib env xs
    return (app.observe (.same (.flag true)),← close none tail)
  | _ => none

def statement (lib : Library M) (env : Scope) : Reader (Scope × Statement)
  | .word kw :: .word id :: .gt :: xs => declaration lib env kw id xs
  | xs => do
    let (s,tail) ← assertion lib env xs
    return ((env,s),tail)

def statements (lib : Library M) : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,xs => do
    let ((next,s),tail) ← statement lib env xs
    return s :: (← statements lib n next tail)

def kinds (closed : Bool) : Lex.Tokens → Tokens
  | [] => []
  | t :: ts =>
    let ends := match t.kind with | .rp | .rc => true | _ => false
    let starts := match t.kind with | .word "assert" => true | _ => false
    let rest := t.kind :: kinds ends ts
    if closed && t.line && starts then .semi :: rest else rest

def parse (lib : Library M) (ts : Lex.Tokens) :=
  statements lib ts.length {} (kinds false ts)

end JsProof.Test262.StringScripts.Parser
