import Test262HTMLDDANullishCases

/-! Eleven lexical pieces, each ending at a completed statement.
The proposed cuts are untrusted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDANullish
open JsProof.Test262.Runtime (Tokens)

inductive Role where
  | helpers | basicLoop | relations | arithmetic | effects
  | invalid | grouped | longValid | longAfter | longBefore | chains
  deriving Lean.ToExpr, Repr, DecidableEq

def roles : List Role :=
  [.helpers,.basicLoop,.relations,.arithmetic,.effects,
   .invalid,.grouped,.longValid,.longAfter,.longBefore,.chains]

def decode : Role → Input → Option Program
  | .helpers => helperDeclarations
  | .basicLoop => basics
  | .relations => probes false
  | .arithmetic => probes true
  | .effects => readEffects
  | .invalid => readCalls true 4
  | .grouped => readCalls false 8
  | .longValid => readCalls false 1
  | .longAfter | .longBefore => readCalls true 1
  | .chains => readChains

def parse (role : Role) (ts : Tokens) : Option Program := do
  guard (safe ts)
  decode role (ts.map Runtime.Token.lexeme)

def starts (role : Role) (s : String) : Bool :=
  match role with
  | .helpers => true
  | _ => match bytes s with
    | '\n'::_ | '\r'::_ => true
    | _ => false

structure Piece where
  text : String
  tokens : Tokens
  plan : Program
  deriving Lean.ToExpr

def propose (role : Role) (s : String) : Option Piece := do
  let ts ← lexAll s
  let p ← parse role ts
  return ⟨s,ts,p⟩

def seek (role : Role) : String → List String → Option (Piece × List String)
  | _,[] => none
  | pending,line::lines => do
    let text := pending ++ line
    if let some part := propose role text then return (part,lines)
    seek role (text ++ "\n") lines

def proposeAll : List Role → List String → Option (List Piece)
  | [],[] => some []
  | [],_ => none
  | [r],lines => do
    let text := "\n" ++ String.intercalate "\n" lines
    return [← propose r text]
  | r::rs,lines => do
    let start := match r with | .helpers => "" | _ => "\n"
    let (p,more) ← seek r start lines
    return p :: (← proposeAll rs more)

def proposal (body : String) := proposeAll roles (body.splitOn "\n")

def inspect (role : Role) (s : String) : Option Bool := do
  let part ← propose role s
  return check part.plan

def classify (body : String) : String := Id.run do
  let some pieces := proposal body | return "syntax"
  if pieces.all (fun p => check p.plan) then return "selected"
  return "execution"

end JsProof.Test262.HTMLDDANullish
