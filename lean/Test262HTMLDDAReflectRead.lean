import Test262HTMLDDAReflectReadData
import Test262HTMLDDAReflectReadRestrict
import Test262HTMLDDAReflectReadTraps

/-! A segment may start at a reset of the target or an independent
query. Names are shared by a fixed outer Script scope. All body bytes
belong to exactly one ordered part. The proposed line cuts never
enter the trusted base. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAReflect
open BoundInvocation (Input)
open JsProof.Test262.Runtime (Tokens)

inductive Role where
  | data | resize | write | attributes | primitives | extensions | configure | enumerate
  | exchange | writable | numeric | functions | results | claim | coercion
  deriving Lean.ToExpr, Repr, DecidableEq

def roles : List Role :=
  [.data,.resize,.write,.attributes,.primitives,.extensions,.configure,.enumerate,
   .exchange,.writable,.numeric,.functions,.results,.claim,.coercion]

def decode : Role → Input → Option Program
  | .data => readData
  | .resize => readArray
  | .write => readWrite
  | .attributes => readView
  | .primitives => readPrimitives
  | .extensions => readExtensions
  | .configure => readConfigure
  | .enumerate => readEnumerable
  | .exchange => readExchange
  | .writable => readWritable
  | .numeric => readNumeric
  | .functions => readFunctions
  | .results => readResults
  | .claim => readClaim
  | .coercion => readCoercion

def parse (role : Role) (ts : Tokens) : Option Program := do
  guard (safe ts)
  decode role (ts.map Runtime.Token.lexeme)

def starts (role : Role) (s : String) : Bool :=
  match role with
  | .data => true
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
    let start := match r with | .data => "" | _ => "\n"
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

end JsProof.Test262.HTMLDDAReflect
