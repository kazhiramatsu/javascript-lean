import Test262DynamicOptionIdentity

/-!
Read an unbroken return of promise.then, the complete assertion on the caught error constructor and the exact Promise.all continuation. Labels must be string literals and contribute only to failure messages. Every checked name comes from the matching binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Fault.Read
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (name take sameLine)

def literal : Reader Literal
  | ⟨.word "Symbol",_⟩ :: ⟨.lp,_⟩ :: ⟨.str desc,_⟩ :: ⟨.rp,_⟩ :: t =>
      some (.symbol desc,t)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: t => some (.object,t)
  | ts => do
    if let some (d,t) := ModuleAsync.Read.literal ts then return (.scalar d,t)
    let ⟨.word digits,_⟩ :: t := ts | none
    return (.scalar (.big (← decimalBigInt (bytes digits))),t)

def options : Reader Options
  | ⟨.lc,_⟩ :: ⟨.word "with",_⟩ :: ⟨.colon,_⟩ :: t => do
    if let ⟨.lc,_⟩ :: ⟨.str k,_⟩ :: ⟨.colon,_⟩ :: u := t then
      let (v,rest) ← literal u
      return (.entry k v,← take [.rc,.rc] rest)
    let (v,t) ← literal t
    return (.field v,← take [.rc] t)
  | t => do
    let (v,t) ← literal t
    return (.raw v,t)

def helper (ts : Tokens) : Option (String × Tokens) := do
  let (test,t) ← name (← take [.word "function"] ts)
  let (promise,t) ← name (← take [.lp] t)
  let (label,t) ← name (← take [.comma] t)
  let t ← take [.rp,.lc,.word "return"] t
  guard (sameLine t)
  let t ← take [.word promise,.dot,.word "then",.lp,.word "function",.lp,.rp,.lc,.word "throw"] t
  guard (sameLine t)
  let ⟨.str _,_⟩ :: t ← take [.word "new",.word "Test262Error",.lp] t | none
  let ⟨.str _,_⟩ :: t ← take [.plus,.word label,.plus] t | none
  let (err,t) ← name (← take [.rp,.semi,.rc,.comma,.word "function",.lp] t)
  guard (Modules.distinct [test,promise,label,err])
  let t ← take [.rp,.lc,.word "assert",.dot,.word "sameValue",.lp,.word err,.dot,
    .word "constructor",.comma,.word "TypeError",.comma,.word label,.rp,.semi] t
  return (test,← take [.rc,.rp,.semi,.rc] t)

def testAt (test : String) (ts : Tokens) : Option (Call × Tokens) := do
  let ⟨.str path,_⟩ :: t ← take [.word test,.lp,.word "import",.lp] ts | none
  let (v,t) ← options (← take [.comma] t)
  let ⟨.str _,_⟩ :: t ← take [.rp,.comma] t | none
  return (⟨.text path,v⟩,← take [.rp] t)

def more (test : String) : Nat → Reader (List Call)
  | _,⟨.rb,_⟩ :: t => some ([],t)
  | n+1,⟨.comma,_⟩ :: t => do
    let (c,t) ← testAt test t
    let (rest,t) ← more test n t
    return (c :: rest,t)
  | _,_ => none

def batch (ts : Tokens) : Option Program := do
  let (test,t) ← helper ts
  let (first,t) ← testAt test (← take [.word "Promise",.dot,.word "all",.lp,.lb] t)
  let (rest,t) ← more test t.length t
  let t ← take [.rp,.dot,.word "then",.lp,.word "function",.lp,.rp,.lc,.rc,.rp] t
  let [] ← secondThen t | none
  return .batch first rest

def parse (ts : Tokens) : Option Program := single ts <|> batch ts

def source (strict : Bool) (body : String) : Option Program := do
  parse (← Scan.tokenize strict body)

theorem parsed {strict body p} (h : source strict body = some p) :
    ∃ ts, Scan.Scanned true (bytes body) ts ∧ parse ts = some p := by
  obtain ⟨ts,lexed,ok⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,Scan.scanned lexed,ok⟩

end JsProof.Test262.DynamicOption.Fault.Read
