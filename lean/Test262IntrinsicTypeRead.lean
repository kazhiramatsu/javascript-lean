import Test262IntrinsicTypeSyntax

/-!
Require an exact reference in every operand. In particular, the value
tested against NaN must be the same path or variable. The reader for a
single claim also exposes the tail to a separate property-helper profile.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicType
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyCall.Read (init assertionEnd)

def path (t : Tokens) : Option (Path × Tokens) := do
  let (root,t) ← word t
  if let some u := take [.dot,.word "prototype",.dot] t then
    let (m,u) ← word u
    if m != "length" then return (.member root m,u)
  if let some u := take [.dot] t then
    let (m,u) ← word u
    if m != "length" then return (.field root m,u)
  return (.global root,t)

def start (t : Tokens) : Option (Option (String × Path) × Tokens) := do
  if let some (x,t) := init t then
    let (src,t) ← path t
    return (some (x,src),← take [.semi] t)
  return (none,t)

def ref (binding : Option (String × Path)) (t : Tokens) : Option (Path × Tokens) := do
  if let some (x,src) := binding then return (src,← take [.word x] t)
  path t

def expr (binding : Option (String × Path)) (t : Tokens) :
    Option ((Path × Probe) × Tokens) := do
  if let some t := take [.word "typeof"] t then
    if let some t := take [.lp] t then
      let (p,t) ← ref binding t
      return ((p,.typeOf),← take [.rp] t)
    let (p,t) ← ref binding t
    return ((p,.typeOf),t)
  let (p,t) ← ref binding t
  return ((p,.arity),← take [.dot,.word "length"] t)

def claim (ts : Tokens) : Option (Claim × Tokens) := do
  let (binding,t) ← start ts
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
  let ((src,probe),t) ← expr binding t
  let (expected,t) ← ProxyOrigin.Read.literal (← take [.comma] t)
  return (⟨src,binding.map Prod.fst,probe,expected⟩,← assertionEnd t)

def nonNaN (c : Claim) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp] ts
  let (src,t) ← ref (c.alias.map fun x => (x,c.source)) t
  guard (src = c.source)
  assertionEnd (← take [.comma,.word "NaN"] t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (c,t) ← Read.claim ts
  if let [] := t then return ⟨c,false⟩
  let [] ← Read.nonNaN c t | none
  return ⟨c,true⟩
end JsProof.Test262.IntrinsicType
