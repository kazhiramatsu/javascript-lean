import Test262TemporalLeapArguments

/-!
Fix the site at the first operation. Consume every subsequent assignment and
assertion. A property reads the most recently assigned result, and let is
required for any reassignment. The helper arity includes month codes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLeap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Leap
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Ready Op)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)
open TemporalLex (word take arrow string family Reader endTest)
open TemporalText.Read (many)

namespace Parser

def expect (name : String) (ts : Tokens) : Option (Expect × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word name] ts then
    if let some t := take [.dot,.word "epochNanoseconds",.comma] t then
      let (.big n,t) ← TemporalConstruct.literal t | none
      return (.epoch n,← endTest t)
    let t ← take [.comma] t
    if let some t := take [.word "true"] t then return (.equality true,← endTest t)
    if let some t := take [.word "false"] t then return (.equality false,← endTest t)
    let (.integer n,t) ← TemporalText.Read.expected t | none
    return (.sign n,← endTest t)
  let (k,t) ← word (← take [.word "TemporalHelpers",.dot] ts)
  let methods : List TemporalHelpers.Helper := [.duration,.dateTime,.time,.monthDay,.yearMonth,.date]
  let fn ← methods.find? (fun h => h.name == k)
  let (xs,t) ← many fn.arity (← take [.lp,.word name] t)
  return (.helper fn xs,← endTest t)

structure Scope where
  writable : Bool
  names : List String := []
  updates : List String := []

def lhs (env : Scope) (ts : Tokens) : Option (Scope × String × Tokens) := do
  let (k,t) ← word ts
  if k = "const" ∨ k = "let" then
    let (n,t) ← word t
    guard (["result","result1","result2","result3","result4"].contains n && !env.names.contains n)
    let changes := if k = "let" then n :: env.updates else env.updates
    return ({env with names := n :: env.names, updates := changes},n,← take [.eq] t)
  guard (env.updates.contains k)
  return (env,k,← take [.eq] t)

def step (b : Option Fixture) (env : Scope) (ts : Tokens) :
    Option (Site × Step × Scope × Tokens) := do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts then
    let (req,t) ← request b (← arrow t)
    return (req.site,⟨req.reject,req.attempt,none⟩,env,← endTest t)
  let (env,name,t) ← lhs env ts
  let (req,t) ← request b t
  let (e,t) ← expect name (← take [.semi] t)
  return (req.site,⟨req.reject,req.attempt,some e⟩,env,t)

def rest (b : Option Fixture) (s : Site) : Nat → Scope → Source → List Step → Tokens →
    Option (List Block)
  | _,_,src,xs,[] => some [⟨src,xs.reverse⟩]
  | 0,_,_,_,_ => none
  | n+1,env,src,xs,ts => do
    if let some t := take [.word "arg",.eq] ts then
      guard env.writable
      let (arg,t) ← source t
      let tail ← rest b s n env arg [] t
      return ⟨src,xs.reverse⟩ :: tail
    let (site,x,env,t) ← step b env ts
    guard (site.family = s.family ∧ site.op = s.op)
    rest b s n env src (x::xs) t

def read (ts : Tokens) : Option Program := do
  let (b,t) ← binding ts
  let (decl,t) ← word t
  guard (decl = "let" ∨ decl = "const")
  let (src,t) ← source (← take [.word "arg",.eq] t)
  let (site,x,env,t) ← step b {writable := decl == "let"} t
  return ⟨site,b,← rest b site 12 env src [x] t⟩

end Parser

abbrev parse := Parser.read

end JsProof.Test262.TemporalLeap
