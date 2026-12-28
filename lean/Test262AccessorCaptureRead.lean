import Test262AccessorCaptureArray

/-!
Two computed names and both use sites are read independently. Retain both operands of each concatenation and both assertion expectations. Only constant string operands and a simple setter binding are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorCapture
open Values (Text Datum Number)
open Objects
open Classes.DecimalKeys (splitBind)
open Classes.WithComputed (Prim Expression Item Assertion Assignment State)

abbrev Tokens := Classes.WithComputed.Tokens
abbrev Tag := Classes.WithComputed.Kind
def lex := Classes.WithComputed.lexAll

structure Concat where
  left : Text
  right : Text
  deriving Repr, DecidableEq, Lean.ToExpr

def Concat.value (e : Concat) := e.left ++ e.right

structure Program where
  getter : Concat
  value : Text
  setter : Concat
  first : Text
  expected : Text
  second : Text
  rhs : Text
  saved : Text
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def take : List Tag → Tokens → Option Tokens
  | [],ts => some ts
  | k::ks,t::ts => if k = t.kind then take ks ts else none
  | _,_ => none

def text : Tokens → Option (Text × Tokens)
  | ⟨.text s,_⟩::ts => some (s,ts)
  | _ => none

def array (ts : Tokens) : Option (Concat × Tokens) := do
  let t ← take [.lb,.lb,.word "_",.assign] ts
  let (l,t) ← text t
  let (r,t) ← text (← take [.binary .add] t)
  pure (⟨l,r⟩,← take [.rb,.rb] t)

def key (ts : Tokens) : Option (Text × Tokens) := do
  let (k,t) ← text (← take [.word "obj",.lb] ts)
  pure (k,← take [.rb] t)

def same (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] ts

def script (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "var",.word "_",.semi,.word "var",.word "stringSet",.semi,
    .word "var",.word "obj",.assign,.lc,.word "get"] ts
  let (g,t) ← array t
  let t ← take [.lp,.rp,.lc,.word "return"] t
  let ⟨.text result,false⟩::t := t | none
  let t ← take [.semi,.rc,.comma,.word "set"] t
  let (s,t) ← array t
  let t ← take [.lp,.word "param",.rp,.lc,.word "stringSet",.assign,.word "param",
    .semi,.rc,.rc,.semi] t
  let (k1,t) ← key (← same t)
  let (a,t) ← text (← take [.comma] t)
  let (k2,t) ← key (← take [.rp,.semi] t)
  let (rhs,t) ← text (← take [.assign] t)
  let t ← same (← take [.semi] t)
  let (b,t) ← text (← take [.word "stringSet",.comma] t)
  pure (⟨g,result,s,k1,a,k2,rhs,b⟩,← take [.rp,.semi] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,read,ok⟩ := splitBind ok
    cases tail with
    | nil => cases ok;exact read
    | cons => cases ok
  · intro ok
    rw [parse,ok]
    rfl

end JsProof.Test262.AccessorCapture
