import Test262DeleteScriptTerms

/-!
Read declarations, writes, direct and stored deletion, old-style
conditional throws and a single caught missing-binding access.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteScript
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target ctx)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

namespace Read
open ProtoRealm.Read (take word)
open ObjectBox.Read (assertionEnd)
open ProxyOrigin.Read (sameLine stringKey)

def term (t : Tokens) := expr (t.length+1) t

def thrown (t : Tokens) : Option (Option Expr × Tokens) := do
  let t ← take [.word "throw"] t
  sameLine t
  let (.string _,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t) | none
  let (diag,t) ← if let some t := take [.plus] t then do
    let (e,t) ← term t
    pure (some e,t)
  else pure (none,t)
  return (diag,← take [.rp,.semi,.rc] t)

def test (t : Tokens) : Option (Statement × Tokens) := do
  let (e,t) ← term (← take [.lp] t)
  let (cmp,t) ← if let some t := take [.same] t then pure (Compare.ne,t)
    else pure (.eq,← take [.word "!=="] t)
  let (v,t) ← expected t
  let (suffix,t) ← thrown (← take [.rp,.lc] t)
  return (.expect e cmp v suffix,t)

def assertion (t : Tokens) : Option (Statement × Tokens) := do
  if let some t := take [.dot,.word "sameValue",.lp] t then
    let (e,t) ← term t
    let (v,t) ← expected (← take [.comma] t)
    return (.expect e .same v none,← assertionEnd t)
  let (e,t) ← term (← take [.lp] t)
  return (.expect e .same (flag true) none,← assertionEnd t)

def caught (t : Tokens) : Option (Statement × Tokens) := do
  let (x,t) ← word (← take [.lc] t)
  guard (writable x)
  let (v,t) ← primitive (← take [.eq] t)
  let (none,t) ← thrown (← take [.semi,.word "delete",.word x,.semi,.word x,.semi] t) | none
  let (none,t) ← thrown (← take [.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.word "e",
    .word "instanceof",.word "ReferenceError",.word "!==",.word "true",.rp,.lc] t) | none
  return (.caught x v,← take [.rc] t)

def declaration (t : Tokens) : Option (Statement × Tokens) := do
  if let some t := take [.word "foo",.eq,.word "function",.lp,.rp,.lc,.word "bIsFooCalled",
      .eq,.word "true",.semi,.rc,.semi] t then return (.callback,t)
  let (x,t) ← word t
  guard (writable x)
  if let some t := take [.semi] t then return (.declare x none,t)
  let (init,t) ← term (← take [.eq] t)
  return (.declare x (some init),← take [.semi] t)

def setter (t : Tokens) : Option (Statement × Tokens) := do
  let (x,t) ← word t
  guard (writable x || functionName x)
  let (target,t) ← if let some t := take [.dot] t then do
    let (k,t) ← word t
    guard (k == "prop" || (k == "prototype" && x == "Palette"))
    pure (Target.member x (str k),t)
  else do
    guard (writable x)
    pure (.binding x,t)
  let (e,t) ← term (← take [.eq] t)
  return (.set target e,← take [.semi] t)

def statement (t : Tokens) : Option (Statement × Tokens) := do
  if let some t := take [.word "function"] t then
    let (x,t) ← word t
    guard (functionName x)
    return (.function x,← take [.lp,.rp,.lc,.rc] t)
  if let some t := take [.word "var"] t then return ← declaration t
  if let some t := take [.word "assert"] t then return ← assertion t
  if let some t := take [.word "if"] t then return ← test t
  if let some t := take [.word "try"] t then return ← caught t
  if let some t := take [.word "delete"] t then
    let (e,t) ← term t
    return (.discard (.remove e),← take [.semi] t)
  setter t

def statements : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (s,t) ← statement t
    return s::(← statements fuel t)
end Read

def parse (t : Tokens) : Option Program := do
  let code ← Read.statements (t.length+1) t
  guard (code.any Statement.observed)
  return ⟨code⟩
end JsProof.Test262.DeleteScript
