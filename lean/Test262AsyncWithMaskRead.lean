import Test262AsyncWithMaskRun
import Test262AsyncFromSyncSyntax

/-!
A direct reader for the noStrict scripts. Every comparison RHS is recovered from the source. A final semicolon in the then callback may be inserted at the right brace. Arrow and postfix updates retain line-terminator restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncWithMask
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)
open GeneratorMeta (V num)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := AsyncFromSync.lexAll

def increment (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "count"] ts)
  take [.increment,.semi] ts

def prelude (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "let",.word "count",.eq,.number 0,.semi,
    .word "var",.word "v",.eq,.number 1,.semi,.word "globalThis",.lb,.word "Symbol",
    .dot,.word "unscopables",.rb,.eq,.lc,.word "v",.colon,.word "true",.comma,
    .rc,.semi,.lc] ts
  take [.word "var",.word "callCount",.eq,.number 0,.semi] (← increment ts)

def binding : Tokens → Bool × Tokens
  | ⟨.word "var",_⟩ :: ⟨.word "ref",_⟩ :: ⟨.semi,_⟩ :: ⟨.word "ref",_⟩ ::
    ⟨.eq,_⟩ :: rest => (true,rest)
  | ⟨.word "var",_⟩ :: ⟨.word "ref",_⟩ :: ⟨.eq,_⟩ :: rest => (true,rest)
  | ts => (false,ts)

def asyncStart : Tokens → Option (Bool × Tokens)
  | ⟨.word "async",_⟩ :: ts => do
    let ts ← tight ts
    pure (true,ts)
  | ts => some (false,ts)

def start (expr : Bool) (input : Tokens) : Option (Bool × Bool × Tokens) := do
  let (asyn,ts) ← asyncStart input
  match ts with
  | ⟨.lp,_⟩ :: ⟨.word "x",_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: rest =>
    guard expr
    pure (asyn,false,rest)
  | ⟨.word "function",_⟩ :: rest =>
    let (gen,ts) := match rest with
      | ⟨.star,_⟩ :: tail => (true,tail)
      | _ => (false,rest)
    let ts ← match expr,ts with
      | true,⟨.word "g",_⟩ :: rest => some rest
      | true,⟨.word "ref",_⟩ :: rest => some rest
      | true,_ => some ts
      | false,_ => take [.word "ref"] ts
    let ts ← take [.lp,.word "x",.rp,.lc] ts
    pure (asyn,gen,ts)
  | _ => none

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def globalV : List Lexeme := [.word "globalThis",.dot,.word "v"]
def localV : List Lexeme := [.word "v"]

def argumentsEnd : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: ts => some ts
  | ⟨.rp,_⟩ :: ts => some ts
  | _ => none

def comparison (source : List Lexeme) (input : Tokens) : Option (V × Tokens) := do
  let ts ← take (same ++ source ++ [.comma]) input
  let (v,ts) ← match ts with
    | ⟨.number n,_⟩ :: rest => if n ≤ 20 then some (num n,rest) else none
    | ⟨.word "undefined",_⟩ :: rest => some (Objects.Value.undef,rest)
    | _ => none
  let ts ← take [.semi] (← argumentsEnd ts)
  return (v,ts)

def counted (name : String) (input : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_⟩ :: ts ← take (same ++ [.word name,.comma]) input | none
  let ts ← argumentsEnd ts
  return (n,ts)

def withStart (ts : Tokens) : Option Tokens := do
  increment (← take [.word "with",.lp,.word "globalThis",.rp,.lc] ts)

def nestedStart : List Lexeme := [.lp,.word "function",.lp,.rp,.lc]
def nestedEnd : List Lexeme := [.rc,.rp,.lp,.rp,.semi]

def body (input : Tokens) : Option (Bool × List V × Tokens) := do
  let (nested,ts) := match take nestedStart input with
    | some rest => (true,rest)
    | none => (false,input)
  let (a,ts) ← comparison localV (← withStart (← increment ts))
  let ts ← take [.rc] ts
  let ts ← if nested then take (nestedEnd ++ nestedStart) ts else some ts
  let ts ← take [.word "var",.word "v",.eq,.word "x",.semi] (← increment ts)
  let (b,ts) ← comparison localV (← withStart ts)
  let ts ← take [.word "v",.eq,.number 20,.semi,.rc] ts
  let (c,ts) ← comparison localV ts
  let (d,ts) ← comparison globalV ts
  if nested then
    let (e,ts) ← comparison localV (← take nestedEnd ts)
    let (f,ts) ← comparison globalV ts
    pure (true,[a,b,c,d,e,f],ts)
  else pure (false,[a,b,c,d],ts)

def observer (asyn : Bool) (ts : Tokens) : Option (Nat × Tokens) := do
  if asyn then
    let ts ← take [.dot,.word "then",.lp,.lp,.rp] ts
    let (n,ts) ← counted "callCount" (← take [.arrow,.lc] (← tight ts))
    let ts := match ts with
      | ⟨.semi,_⟩ :: rest => rest
      | _ => ts
    let ts ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",
      .rp,.semi] ts
    pure (n,ts)
  else
    let (n,ts) ← counted "callCount" (← take [.semi] ts)
    let ts ← take [.semi] ts
    pure (n,ts)

def parse (ts : Tokens) : Option Program := do
  let (expr,ts) := binding (← prelude ts)
  let (asyn,gen,ts) ← start expr ts
  let (nested,seen,ts) ← body ts
  let ts ← take [.word "callCount",.eq,.word "callCount",.plus,.number 1,.semi,.rc] ts
  let ts ← if expr then take [.semi] ts else some ts
  let ts ← take [.word "ref",.lp,.number 10,.rp] ts
  let ts ← if gen then take [.dot,.word "next",.lp,.rp] ts else some ts
  let (calls,ts) ← observer asyn ts
  let (count,ts) ← counted "count" (← take [.rc] (← increment ts))
  let [] ← take [.semi] ts | none
  return ⟨⟨asyn,gen,nested⟩,seen,calls,count⟩

end JsProof.Test262.AsyncWithMask
