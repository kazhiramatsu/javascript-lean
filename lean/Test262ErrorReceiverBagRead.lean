import Test262ErrorReceiverBagRun

/-! Bind all local names, both uses of the Error value and the
instanceof operand. The additional descriptor has a fresh ordinary
non-index string key, and return must be followed by a same-line
object literal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ErrorReceiverBag
open JsProof.Test262.Runtime (Tokens)
open EnumerateOwnFlag (localName text endAssert)
open ProtoRealm.Read (take Reader)
open Assignments (ascii)
open ArrayLengthRestore (natural)
open Values

abbrev lexAll := ProtoRealm.lexAll

def binding (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← localName (← take [.word "var"] ts)
  guard (x != "Error")
  return (x,← take [.eq] t)

def freshName (s : Text) : Bool :=
  match s with
  | [] => false
  | c::_ => (97 ≤ c && c ≤ 122) && DescriptorScripts.ordinaryName s &&
    !(["name","message","description","cause","stack"] : List String).any
      (fun n => ascii n == s)

def construction (ts : Tokens) : Option (String × Text × Tokens) := do
  let (x,t) ← binding ts
  let (s,t) ← text (← take [.word "new",.word "Error",.lp] t)
  return (x,s,← take [.rp,.semi] t)

def defineProbe (source result : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (k,t) ← text (← take [.word "Object",.dot,.word "defineProperty",.lp,.word source,.comma] ts)
  guard (freshName k)
  let ⟨.lc,false⟩::t ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc,
    .word result,.eq,.word "this",.word "instanceof",.word "Error",.semi,.word "return"] t | none
  return (k,← take [.rc,.semi,.rc,.comma,.word "enumerable",.colon,.word "true",.rc,.rp,.semi] t)

def test (result : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "assert",.lp] ts
  let (b,t) := match t with
    | ⟨.bang,_⟩::tail => (false,tail)
    | _ => (true,t)
  return (b,← endAssert (← take [.word result] t))

def parse (ts : Tokens) : Option Program := do
  let (obj,t) ← binding ts
  let (src,msg,t) ← construction (← take [.lc,.rc,.semi] t)
  let (v,t) ← binding t
  let (n,t) ← natural (← take [.lc,.word "value",.colon] t)
  let (result,t) ← binding (← take [.rc,.semi,
    .word src,.dot,.word "description",.eq,.word v,.semi,
    .word src,.dot,.word "message",.eq,.word v,.semi,
    .word src,.dot,.word "name",.eq,.word v,.semi] t)
  guard (obj != src && v != src && v != obj && result != src && result != obj && result != v)
  let (k,t) ← defineProbe src result (← take [.word "false",.semi] t)
  let (b,[]) ← test result (← take [.word "Object",.dot,.word "defineProperties",.lp,
    .word obj,.comma,.word src,.rp,.semi] t) | none
  return ⟨msg,n,k,b⟩

end JsProof.Test262.ErrorReceiverBag
