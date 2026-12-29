import Test262ErrorCreateCopyWitness

/-! An immediately consumed private array of string names. The mapper
cannot alias the Error through a parameter named after it. The check
of ownership must reference the same key and the same created value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ErrorCreateCopy
open JsProof.Test262.Runtime (Tokens)
open EnumerateOwnFlag (localName text endAssert)
open ProtoRealm.Read (take word)
open Assignments (ascii)
open ArrayLengthRestore (natural)
open ErrorReceiverBag (binding freshName construction defineProbe test)
open Values

abbrev lexAll := ProtoRealm.lexAll

def visits (src : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← localName (← take [.lp,.word "Object",.dot,.word "getOwnPropertyNames",
    .lp,.word src,.rp,.rp,.dot,.word "forEach",.lp,.word "function",.lp] ts)
  guard (n != src)
  let (v,t) ← natural (← take [.rp,.lc,.word src,.lb,.word n,.rb,.eq,
    .lc,.word "value",.colon] t)
  let t ← take [.comma,.word "configurable",.colon,.word "true",.rc] t
  let t := match t with | ⟨.semi,_⟩::t => t | _ => t
  return (v,← take [.rc,.rp,.semi] t)

def creation (src : String) (flag : Option String) (t : Tokens) : Option (String × Tokens) := do
  let (target,t) ← binding t
  guard (target != src && flag != some target)
  return (target,← take [.word "Object",.dot,.word "create",.lp,
    .lc,.rc,.comma,.word src,.rp,.semi] t)

def ownership (target : String) (k : Text) (ts : Tokens) : Option Bool := do
  let t ← take [.word "assert",.lp] ts
  let (b,t) := match t with
    | ⟨.bang,_⟩::tail => (false,tail)
    | _ => (true,t)
  let (s,t) ← text (← take [.word target,.dot,.word "hasOwnProperty",.lp] t)
  guard (s == k)
  let [] ← endAssert (← take [.rp] t) | none
  return b

def parse (ts : Tokens) : Option Program := do
  let (src,s,t) ← construction ts
  match t with
  | ⟨.word "var",_⟩::_ =>
    let (flag,t) ← binding t
    guard (flag != src)
    let (n,t) ← visits src (← take [.word "false",.semi] t)
    let (k,t) ← defineProbe src flag t
    let (obj,t) ← creation src (some flag) t
    let (b,t) ← test flag t
    return ⟨s,n,k,.getter b,← ownership obj k t⟩
  | _ =>
    let (n,t) ← visits src t
    let (name,t) ← word (← take [.word src,.dot] t)
    guard (freshName (ascii name))
    let (v,t) ← natural (← take [.eq,.lc,.word "value",.colon] t)
    let (obj,t) ← creation src none (← take [.comma,.word "enumerable",.colon,
      .word "true",.rc,.semi] t)
    return ⟨s,n,ascii name,.assign v,← ownership obj (ascii name) t⟩

end JsProof.Test262.ErrorCreateCopy
