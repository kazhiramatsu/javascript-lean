import Test262FunctionNameAssignmentTemplate

/-! Parse the local, global, with, parameter and block assignment sites. An explicitly named expression has an additional check on its retained self cell. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)

def lhs (path : List Lexeme) :=
  take ([.word "assert",.dot,.word "sameValue",.lp] ++
    path ++ [.dot,.word "name",.comma])

def inspect (site : Site) (path : List Lexeme) (ts : Tokens) : Option (Query × Tokens) := do
  let (yes,no,t) ← FunctionNameFor.branch (← lhs path ts)
  return (⟨site,yes,no⟩,t)

def assigned (site : Site) (name : String) (t : Tokens) : Option (Query × Tokens) := do
  inspect site [.word name] (← take [.word name,.eq,slot,.semi] t)

def start (ts : Tokens) : Option (Script × Tokens) := do
  let (a,t) ← assigned .localVar "assignment"
    (← take [.word "var",.word "assignment",.semi] ts)
  let (b,t) ← assigned .scriptVar "globalVar" t
  let t ← take [.word "var",.word "obj",.eq,.lc,.word "dynamic",.colon,.word "null",.rc,.semi,
    .word "with",.lp,.word "obj",.rp,.lc,.word "dynamic",.eq,slot,.semi,.rc] t
  let (c,t) ← inspect .withVar [.word "obj",.dot,.word "dynamic"] t
  return ([a,b,c],t)

def invocation (ts : Tokens) : Option (Script × Tokens) := do
  let t ← take [.lp,.word "function",.word "namedLambda",.lp,.word "param1",.comma,
    .word "param2",.rp,.lc,.word "var",.word "assignedToNamedLambda",.semi,
    .word "assignedToNamedLambda",.eq,.word "namedLambda",.eq,slot,.semi] ts
  let (title,t) ← FunctionNameFor.string (← lhs [.word "namedLambda"] t)
  let (a,t) ← inspect .rhs [.word "assignedToNamedLambda"] (← take [.rp,.semi] t)
  let (b,t) ← assigned .param "param1" t
  let (c,t) ← assigned .lexicalShadow "param1" (← take [.lc,.word "let"] t)
  let (d,t) ← assigned .outerParam "param2" t
  return ([⟨.self,title,title⟩,a,b,c,d],← take [.rc,.rc,.rp,.lp,.rp,.semi] t)

def innerBlock (ts : Tokens) : Option (Script × Tokens) := do
  let t ← take [.lc,.word "let",.word "nextedLexical1",.comma,.word "nextedLexical2",
    .semi,.lc,.word "let"] ts
  let (a,t) ← assigned .nested "nextedLexical1" t
  let (b,t) ← assigned .outerLexical "nextedLexical2" t
  return ([a,b],← take [.rc,.rc] t)

def basic (ts : Tokens) : Option Script := do
  let (a,t) ← start ts
  let (b,t) ← invocation t
  let (c,[]) ← innerBlock t | none
  return a ++ b ++ c

end JsProof.Test262.FunctionNameAssignment
