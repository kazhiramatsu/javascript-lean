import Test262JSONRawSyntax

/-! Closed throw checks. One optional const array is consumed by
one for-of loop with a distinct local name. Every template references
the actual iteration variable. Only repeated direct checks may follow. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.JSONRaw
open Values (Text)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

def expected : Reader Expected
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: ts => do
    let ts ← consume [.comma,.lp,.rp,.arrow,.lc] ts
    match name with
    | "SyntaxError" => return (.syntaxError,ts)
    | "TypeError" => return (.typeError,ts)
    | _ => none
  | _ => none

def direct (ts : Input) : Option (Statement × Input) := do
  let (goal,ts) ← expected ts
  let (a,.semi :: .rc :: rest) ← call ts | none
  return (.rejects a goal,← finish rest)

def boundary (name : String) (ts : Input) : Option (Pattern × Input) := do
  let (goal,ts) ← expected ts
  let ts ← consume [.word "JSON",.dot,.word "rawJSON",.lp,.word "#template"] ts
  let .str left :: .word x :: .str right :: .rp :: .semi :: .rc :: ts := ts | none
  guard (x = name)
  return (⟨left,right,goal⟩,← finish ts)

def templates (name : String) : Nat → Reader (List Pattern)
  | 0,_ => none
  | _+1,.rc :: tail => some ([],tail)
  | n+1,ts => do
    let (test,ts) ← boundary name ts
    let (more,rest) ← templates name n ts
    return (test :: more,rest)

def strings : Nat → Reader (List Text)
  | _+1,.rb :: rest => some ([],rest)
  | _+1,.str x :: .rb :: rest => some ([x],rest)
  | n+1,.str x :: .comma :: rest => do
    let (xs,tail) ← strings n rest
    return (x::xs,tail)
  | _,_ => none

def loop : Reader Statement
  | .word "const" :: .word source :: .eq :: .lb :: ts => do
    let (values,.semi :: .word "for" :: .lp :: .word "const" :: .word name :: ts) ←
      strings 257 ts | none
    guard (BoundInvocation.distinct [source,name] && !values.isEmpty)
    let ts ← consume [.word "of",.word source,.rp,.lc] ts
    let (tests,rest) ← templates name 65 ts
    guard (!tests.isEmpty)
    return (.loop values tests,rest)
  | _ => none

def statements : Nat → Input → Option Program
  | _+1,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (s,ts) ← direct ts
    return s :: (← statements n ts)

def parse (ts : Runtime.Tokens) : Option Program := do
  let ts ← separated ts
  guard (!ts.isEmpty)
  if let .word "const" :: _ := ts then
    let (s,tail) ← loop ts
    return s :: (← statements 129 tail)
  statements 129 ts

end JsProof.Test262.JSONRaw
