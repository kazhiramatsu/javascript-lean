import Test262StringBuildRun

/-! Method aliases are distinct from data bindings. A call may
compare against a prior primitive binding, read after all conversion
effects. RangeError, TypeError and harness errors remain distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.StringBuild
abbrev lexAll := DataViewNumericScan.lexAll
namespace Parser
open StringScripts.Parser (Scope params argument receiver endStmt kinds)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)
open BoxedMethod.Parser (literal callback)

def reference (env : Scope) : Reader String
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word name :: xs => do
    let _ ← method name
    return (name,xs)
  | .word name :: xs => do return (← env.alias name,xs)
  | _ => none

def declaration (env : Scope) (kw name : String) :
    Reader (Scope × Statement) := fun ts => do
  guard (env.safe name ∧ (kw = "let" ∨ kw = "const" ∨ kw = "var"))
  if let some (m,tail) := reference env ts then
    let next := {env with aliases := (name,m) :: env.aliases}
    return ((next,.capture name m),← endStmt tail)
  let (x,tail) ← argument env ts
  let writable := kw != "const"
  return ((env.bind name writable,.bind name writable x),← endStmt tail)

def application (env : Scope) : Reader Application := fun ts => do
  if let some (m,tail) := reference env ts then
    let .dot :: .word "call" :: .lp :: xs := tail | none
    let (r :: args,rest) ← params env xs.length xs | none
    return (⟨m,true,r,args⟩,rest)
  let (r,.dot :: .word m :: .lp :: xs) ← receiver env ts | none
  let _ ← method m
  let (args,rest) ← params env xs.length xs
  return (⟨m,false,r,args⟩,rest)

def same (env : Scope) : Reader Statement
  | .word "typeof" :: xs => do
    let (name,.comma :: .text s :: rest) ← reference env xs | none
    return (.typeOf name s,← close none rest)
  | .word id :: .comma :: xs => do
    guard (env.values.contains id)
    let (d,rest) ← literal xs
    return (.read id d,← close none rest)
  | xs => do
    let (app,.comma :: tail) ← application env xs | none
    if let .word id :: rest := tail then
      if env.values.contains id then return (.invoke app (.previous id),← close none rest)
    let (d,rest) ← literal tail
    return (.invoke app (.same d),← close none rest)

def error : String → Option Expected
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | "Test262Error" => some .harness
  | _ => none

def assertion (env : Scope) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => same env xs
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word kind :: .comma :: xs => do
    let inside ← callback xs
    let body := match inside with | .word "return" :: rest => rest | _ => inside
    let (app,tail) ← application env body
    return (.invoke app (← error kind),← close none (← blockEnd tail))
  | _ => none

def statement (env : Scope) : Reader (Scope × Statement)
  | .word kw :: .word id :: .gt :: xs => declaration env kw id xs
  | xs => do
    let (s,tail) ← assertion env xs
    return ((env,s),tail)

def statements : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,xs => do
    let ((next,s),tail) ← statement env xs
    return s :: (← statements n next tail)

end Parser

def parse (ts : Lex.Tokens) :=
  Parser.statements ts.length {} (StringScripts.Parser.kinds false ts)

end JsProof.Test262.StringBuild
