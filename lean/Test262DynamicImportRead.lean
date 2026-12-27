import Test262DynamicImport

/-!
No proposal phase, spread or arbitrary attributes object is accepted. All concrete suffixes retain argument count and trailing-comma status. The optional global var and function share one script binding. Their spelling is fixed to avoid capturing another name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicSyntax.Read
open ModuleAsync.Read (take sameLine)

def suffix : Reader Tail
  | ⟨.rp,_⟩ :: t => some (⟨false,false⟩,t)
  | ⟨.comma,_⟩ :: ⟨.rp,_⟩ :: t => some (⟨false,true⟩,t)
  | ⟨.comma,_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ⟨.rp,_⟩ :: t => some (⟨true,false⟩,t)
  | ⟨.comma,_⟩ :: ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ⟨.comma,_⟩ :: ⟨.rp,_⟩ :: t =>
    some (⟨true,true⟩,t)
  | _ => none

def expr : Nat → Reader Expr
  | 0,_ => none
  | n+1,ts => do
    let t ← take [.word "import",.lp] ts
    if let ⟨.str arg,_⟩ :: t := t then
      let (tail,t) ← suffix t
      return (.literal arg tail,t)
    let (inner,t) ← expr n t
    let (tail,t) ← suffix t
    return (.nested inner tail,t)

def request (ts : Tokens) : Option (Expr × Tokens) := expr ts.length ts

def prelude (ts : Tokens) : Bool × Tokens :=
  match take [.word "var",.word "smoosh",.semi,.word "function",.word "smoosh",
      .lp,.rp,.lc,.rc] ts with
  | some t => (true,t)
  | none => (false,ts)

def arrow (ts : Tokens) : Option Tokens := do
  guard (sameLine ts)
  take [.arrow] ts

def onLine (ts : Tokens) : Option Tokens := do
  guard (sameLine ts)
  return ts

def semi : Tokens → Tokens
  | ⟨.semi,_⟩ :: t => t
  | ts => ts

def endFile (ts : Tokens) : Bool := (semi ts).isEmpty

end JsProof.Test262.DynamicSyntax.Read
