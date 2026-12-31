import Test262ArgumentLoopEditTokens

/-! Each outer declaration has a single zero-formal inner function and a numeric for loop calling it with two arguments. No other local writes are admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLoopEdit
open Objects
open Values (Datum Text)
open DescriptorScripts (Statement)
open ArgumentScripts (Frame Steps)

open JsProof.Test262.Runtime (Tokens Lexeme)

def body : Tokens → Option (Body × Tokens)
  | ⟨.word "var",_⟩::⟨.word "ans",_⟩::⟨.eq,_⟩::ts => do
    let (initial,t) ← number ts
    let (n,t) ← limit (← take [.semi] t)
    guard (n != 0)
    let (atIndex,t) ← number (← take [.lc,.word "if",.lp,.word "i",.word "=="] t)
    let (edit,t) ← patch (← take [.rp,.lc] t)
    let (next,t) ← number (← take [.word "ans",.eq] t)
    let (k,t) ← assertion (← take [.semi,.rc] t)
    return (.repeatAt ⟨initial,n,atIndex,edit,next,k⟩,← take [.word "ans",.rp,.semi,.rc] t)
  | ts => do
    let (edit,t) ← patch ts
    let (k,t) ← assertion t
    let (expect,t) ← number t
    return (.direct edit k expect,← take [.rp,.semi] t)

def block (ts : Tokens) : Option (Block × Tokens) := do
  let ⟨.word "function",_⟩::⟨.word name,_⟩::t := ts | none
  guard (Realm.scriptIdentifier name && !["f","ans","i","assert"].contains name)
  let t ← take [.lp,.rp,.lc,.word "function",.word "f",.lp,.rp,.lc] t
  let (action,t) ← body t
  let (n,t) ← limit (← take [.rc] t)
  let (a,t) ← number (← take [.word "f",.lp] t)
  let (b,t) ← number (← take [.comma] t)
  let t ← take [.rp,.semi,.rc,.word name,.lp,.rp,.semi] t
  return (⟨name,action,n,a,b⟩,t)

def more : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (b,t) ← block ts
    return b::(← more n t)
  | _,_ => none

def parse (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  more 8 ts

end JsProof.Test262.ArgumentLoopEdit
