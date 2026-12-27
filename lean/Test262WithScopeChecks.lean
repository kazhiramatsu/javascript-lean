import Test262WithScopeTerms

/-!
Assertions are parsed only in the outer Script. The empty catch around
an unbound reference is recognized separately. A successful probe will
require the initial ReferenceError, even though the catch would also
swallow the deliberately thrown test error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take name)
open ProxyOrigin.Read (sameLine)

def failure (ts : Tokens) : Option (Diagnostic × Tokens) := do
  let t ← expect (.word "throw") ts
  sameLine t
  let t ← take [.word "new",.word "Test262Error",.lp] t
  let ⟨.str text,_⟩::rest := t | none
  let (value,t) ← match expect .plus rest with
    | none => some (none,rest)
    | some more => do
      let (a,t) ← atom more
      pure (some a,t)
  return (⟨text,value⟩,← finish (← expect .rp t))

def catchHead (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "catch",.lp] ts)
  return (x,← take [.rp,.lc] t)

def probe (ts : Tokens) : Option (Stmt × Tokens) := do
  let (x,t) ← name ts
  let (d,t) ← failure (← finish t)
  guard d.showValue.isNone
  let (k,t) ← catchHead (← expect .rc t)
  return (.probe x d.text k,← expect .rc t)

def same (ts : Tokens) : Option (Stmt × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (a,t) ← atom t
  let (b,t) ← atom (← expect .comma t)
  let t := match t with
    | ⟨.comma,_⟩::⟨.str _,_⟩::rest => rest
    | _ => t
  return (.same a b,← finish (← expect .rp t))

def test (ts : Tokens) : Option (Stmt × Tokens) := do
  let (cond,t) ← condition ts
  let (d,t) ← failure (← expect .lc t)
  return (.failIf cond d,← expect .rc t)

def simple (ts : Tokens) : Option (Stmt × Tokens) := do
  let (dest,t) ← place ts
  let (v,t) ← rhs (← expect .eq t)
  return (.put (.store dest) v,← finish t)
end Read
end JsProof.Test262.WithScope
