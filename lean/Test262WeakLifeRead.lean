import Test262WeakLifeSyntax

/-!
Whole-body parsing. Constructor calls and method invocations remain
distinct. The detached form resolves Function.prototype.call before
evaluating its receiver. An expected TypeError cannot absorb a failed
parse, a failed lookup or an unsupported expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakLife
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open KeyedTable (State Leaf value bound verifyRead)
open Weak (Method Frame Action Reply)

namespace Read
open KeyedTable.Read (take word text items Reader)

def construct : Reader Expr := fun t => do
  let n := take [.word "new"] t
  let (b,t) ← brand (n.getD t)
  let t ← take [.lp] t
  if let some t := take [.rp] t then
    return (.construct b n.isSome (.leaf (.literal .undef)),t)
  let (a,t) ← operand t
  return (.construct b n.isSome a,← take [.rp] t)

def invocation : Reader Expr := fun t => do
  let (x,t) ← name t
  let t ← take [.dot] t
  if let some t := take [.word "call",.lp] t then
    let (r,t) ← operand t
    if let some t := take [.rp] t then return (.invoke (.borrowed x r) [],t)
    let (args,t) ← items operand .rp 5 (← take [.comma] t)
    return (.invoke (.borrowed x r) args,t)
  let (m,t) ← method t
  let (args,t) ← items operand .rp 5 (← take [.lp] t)
  return (.invoke (.direct x m) args,t)

def query : Reader Expr := fun t => do
  if let some t := take [.word "typeof"] t then
    let (a,t) ← intrinsic t
    return (.typeOf a,t)
  if let some t := take [.word "Object",.dot,.word "isExtensible",.lp] t then
    let (x,t) ← name t
    return (.extensible x,← take [.rp] t)
  let (x,t) ← name t
  let (b,t) ← brand (← take [.word "instanceof"] t)
  return (.instanceOf x b,t)

def effect : Reader Expr := fun t => invocation t <|> construct t

def expression : Reader Expr := fun t => do
  if let some ans := effect t <|> query t then return ans
  let (a,t) ← operand t
  return (.plain a,t)

def close (t : Tokens) : Option Tokens := do
  if let some t := take [.rp,.semi] t then return t
  let (_,t) ← text (← take [.comma] t)
  take [.rp,.semi] t

def typeError : Reader Command := fun t => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] t
  if let some t := take [.word "function",.lp,.rp,.lc] t then
    let (e,t) ← effect t
    return (.raises e,← close (← take [.semi,.rc] t))
  let (e,t) ← effect (← take [.lp,.rp,.arrow] t)
  return (.raises e,← close t)

def same : Reader Command := fun t => do
  let (which,t) ← word (← take [.word "assert",.dot] t)
  guard (which == "sameValue" || which == "notSameValue")
  let (e,t) ← expression (← take [.lp] t)
  let (right,t) ← operand (← take [.comma] t)
  return (.same (which == "sameValue") e right,← close t)

def assignment : Reader Command := fun t => do
  let decl := take [.word "var"] t
  let (x,t) ← name (decl.getD t)
  let (e,t) ← expression (← take [.eq] t)
  return (.assign decl.isNone x e,← take [.semi] t)

def standalone : Reader Command := fun t => do
  let (e,t) ← effect t
  return (.normal e,← take [.semi] t)

def command : Reader Command := fun t =>
  assignment t <|> same t <|> typeError t <|> standalone t

def body : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← command t
    return c::(← body n t)

end Read

def parse (t : Tokens) : Option Program := do
  let cs ← Read.body 64 t
  guard (cs.any Command.observes)
  return ⟨cs⟩
end JsProof.Test262.WeakLife
