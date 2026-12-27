import Test262ModuleAsync

/-!
Two closed clients of the same job queue. The first races a chain
of .then calls with pushes and awaits at module scope. The second
reassigns the binding read by a while condition inside a reaction.
All literal labels, comparison values and callback results come from
the token stream. Neither the event order nor the loop count is input.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJobs
open Values

open ModuleAsync (Update)
abbrev Tokens := ModuleAsync.Tokens
abbrev lexAll := ModuleAsync.lexAll
abbrev Reader := ModuleAsync.Reader

-- The target array is private. A push with an outer await happens
-- before suspension. A push following an await happens on resumption.
inductive Operation where
  | suspend (value : Datum)
  | push (value : Text)
  | waitLength (value : Text)
  deriving Repr, Lean.ToExpr

structure Race where
  expected : List Text
  initial : Datum
  ticks : List Text
  body : List Operation
  deriving Repr, Lean.ToExpr

inductive Observation where
  | length (n : Nat)
  | element (index value : Nat)
  deriving Repr, Lean.ToExpr

structure Replacement where
  slot : String
  steps : List Update
  comparisons : List Observation
  deriving Repr, Lean.ToExpr

inductive Program where
  | race (p : Race)
  | loop (p : Replacement)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .race _ => true
  | .loop _ => false

namespace Read
open ModuleAsync.Read (take name literal)

def labels : Nat → Reader (List Text)
  | 0,_ => none
  | _+1,⟨.rb,_⟩ :: t => some ([],t)
  | n+1,⟨.str x,_⟩ :: t => do
    if let some tail := take [.rb] t then return ([x],tail)
    let (xs,tail) ← labels n (← take [.comma] t)
    return (x :: xs,tail)
  | _,_ => none

def arrow (t : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩ :: t ← take [.dot,.word "then",.lp,.lp,.rp] t | none
  return t

def pushString (a : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str v,_⟩ :: t ← take [.word a,.dot,.word "push",.lp] ts | none
  return (v,← take [.rp] t)

def comparison (a e : String) (t : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "assert",.dot,.word "compareArray",.lp,.word a,.comma,.word e] t
  let t := match t with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: rest => rest
    | _ => t
  take [.rp,.semi,.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t

def ticks (a e : String) : Nat → Reader (List Text)
  | 0,_ => none
  | n+1,ts => do
    let t ← arrow ts
    if let some tail := comparison a e t then return ([],tail)
    let (x,t) ← pushString a t
    let (xs,t) ← ticks a e n (← take [.rp] t)
    return (x::xs,t)

def operations (a : String) : Nat → Tokens → Option (List Operation)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (op,t) ← match ts with
      | ⟨.word "await",_⟩ :: t => do
        if let some (d,tail) := literal t then pure (Operation.suspend d,tail)
        else
          let (v,t) ← pushString a t
          pure (.waitLength v,t)
      | t => do
        let (v,t) ← pushString a t
        pure (.push v,t)
    let rest ← operations a n (← take [.semi] t)
    return op :: rest

def race (ts : Tokens) : Option Race := do
  let (e,t) ← name (← take [.word "var"] ts)
  let (expected,t) ← labels (t.length+1) (← take [.eq,.lb] t)
  let (a,t) ← name (← take [.semi,.word "var"] t)
  guard (a != e)
  let (v,t) ← literal (← take [.eq,.lb,.rb,.semi,.word "Promise",.dot,.word "resolve",.lp] t)
  let (xs,t) ← ticks a e (t.length+1) (← take [.rp] t)
  let body ← operations a (t.length+1) t
  guard (body.any fun op => match op with | .push _ => false | _ => true)
  return ⟨expected,v,xs,body⟩

-- No statement follows the callback's Boolean return. A missing
-- semicolon on a nested assignment is accepted at the line boundary
-- before the next push, which cannot continue the expression.
def steps (a p : String) : Nat → Reader (List Update)
  | 0,_ => none
  | n+1,ts => do
    let t ← arrow (← take [.word "Promise",.dot,.word "resolve",.lp,.rp] ts)
    let t ← take [.lc] t
    let (rest,t) ← match take [.word p,.eq] t with
      | none => pure ([],t)
      | some inner => do
        let (rest,u) ← steps a p n inner
        match u with
        | ⟨.semi,_⟩ :: more => pure (rest,more)
        | ⟨.word x,true⟩ :: _ =>
          guard (x == a)
          pure (rest,u)
        | _ => none
    let ⟨.number v,_⟩ :: t ← take [.word a,.dot,.word "push",.lp] t | none
    let ⟨.word result,false⟩ :: t ← take [.rp,.semi,.word "return"] t | none
    guard (result == "true" || result == "false")
    return (⟨v,result == "true"⟩ :: rest,← take [.semi,.rc,.rp] t)

def observations (a : String) : Nat → Reader (List Observation)
  | 0,_ => none
  | n+1,ts => do
    if let some tail := take [.word "$DONE",.lp,.rp,.semi] ts then return ([],tail)
    let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word a] ts
    let (o,t) ← match t with
      | ⟨.dot,_⟩ :: ⟨.word "length",_⟩ :: ⟨.comma,_⟩ :: ⟨.number v,_⟩ :: t =>
        pure (Observation.length v,t)
      | ⟨.lb,_⟩ :: ⟨.number i,_⟩ :: ⟨.rb,_⟩ :: ⟨.comma,_⟩ :: ⟨.number v,_⟩ :: t =>
        pure (.element i v,t)
      | _ => none
    let (os,t) ← observations a n (← take [.rp,.semi] t)
    return (o::os,t)

def replacement (ts : Tokens) : Option Replacement := do
  let (a,t) ← name (← take [.word "var"] ts)
  let (p,t) ← name (← take [.eq,.lb,.rb,.semi,.word "var"] t)
  guard (a != p)
  let (xs,t) ← steps a p (t.length+1) (← take [.eq] t)
  let t ← take [.semi,.word "while",.lp,.word "await",.word p,.rp,.lc,.rc] t
  let (os,[]) ← observations a (t.length+1) t | none
  guard (!os.isEmpty)
  return ⟨p,xs,os⟩

end Read

def parse (ts : Tokens) : Option Program :=
  (Read.race ts).map Program.race <|> (Read.replacement ts).map Program.loop

end JsProof.Test262.ModuleJobs
