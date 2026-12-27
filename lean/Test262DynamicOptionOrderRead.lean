import Test262DynamicOptionOrderHost
import Test262DynamicOptionScan

/-!
Parse the array declaration, both pushes, the sequence expression with its exact delimiters, a handled refusal and the three assertions. Each reference is tied to the same non-reserved local name. The expected array contents remain independent of both push arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Order
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take name)

structure Program where
  logName : String
  first : Text
  second : Text
  size : Nat
  expectedFirst : Text
  expectedSecond : Text
  deriving Repr

def append (id : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str s,_⟩ :: t ← take [.word id,.dot,.word "push",.lp] ts | none
  return (s,← take [.rp] t)

def observation (id : String) (ts : Tokens) : Option Tokens :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word id] ts

def atIndex (id : String) (i : Nat) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str s,_⟩ :: t ← take [.lb,.number i,.rb,.comma] (← observation id ts) | none
  return (s,← take [.rp,.semi] t)

def script (ts : Tokens) : Option Program := do
  let (id,t) ← name (← take [.word "var"] ts)
  let (a,t) ← append id (← take [.eq,.lb,.rb,.semi,.word "import",.lp] t)
  let (b,t) ← append id (← take [.comma,.lp] t)
  let t ← take [.comma,.word "undefined",.rp,.rp,.dot,.word "then",.lp,.word "null",
    .comma,.word "function",.lp,.rp,.lc,.rc,.rp,.semi] t
  let ⟨.number n,_⟩ :: t ← take [.dot,.word "length",.comma] (← observation id t) | none
  let (x,t) ← atIndex id 0 (← take [.rp,.semi] t)
  let (y,[]) ← atIndex id 1 t | none
  return ⟨id,a,b,n,x,y⟩

def decode (source : String) := Scan.tokenize false source >>= script

structure Parsed (strict : Bool) (source : String) (p : Program) : Prop where
  tokens : ∃ ts, Scan.tokenize strict source = some ts ∧
    Scan.Scanned true (bytes source) ts ∧ script ts = some p

theorem parsed {source p} (ok : decode source = some p) (strict : Bool) :
    Parsed strict source p := by
  obtain ⟨ts,h,raw⟩ := Objects.Assign.bind_some_iff.mp ok
  exact ⟨ts,(Scan.same strict source).trans h,Scan.scanned h,raw⟩

theorem Parsed.source {strict source p} (h : Parsed strict source p) :
    decode source = some p := by
  obtain ⟨ts,read,_,step⟩ := h.tokens
  exact Objects.Assign.bind_some_iff.mpr ⟨ts,(Scan.same strict source).symm.trans read,step⟩

end JsProof.Test262.DynamicOption.Order
