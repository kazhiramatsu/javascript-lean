import Test262AsyncEvalDefaultInvoke
import Test262AsyncFromSyncSyntax

/-!
The outer Script contains exactly one direct call to intrinsic eval in a default parameter and a fixed counter update. Simple parameters may surround that default. Duplicate and reserved identifiers are excluded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncEvalDefault
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight textToken)
open Values (Text)

def lexAll := AsyncFromSync.lexAll

inductive Wrapper where
  | declaration | assigned | initialized | method
  deriving DecidableEq

def wrapper (ts : Tokens) : Wrapper × Tokens :=
  match take [.word "var",.word "obj",.eq,.lc] ts with
  | some ts => (.method,ts)
  | none =>
    match take [.word "var",.word "f",.semi,.word "f",.eq] ts with
    | some ts => (.assigned,ts)
    | none =>
      match take [.word "var",.word "f",.eq] ts with
      | some ts => (.initialized,ts)
      | none => (.declaration,ts)

def star (ts : Tokens) : Bool × Tokens :=
  match take [.star] ts with
  | some ts => (true,ts)
  | none => (false,ts)

def head (w : Wrapper) (ts : Tokens) : Option (Form × Bool × Tokens) := do
  match w with
  | .method =>
    let (g,ts) := star ts
    pure (.method,g,← take [.word "method",.lp] ts)
  | .declaration =>
    let (g,ts) := star (← take [.word "function"] ts)
    pure (.declaration,g,← take [.word "f",.lp] ts)
  | .assigned | .initialized =>
    match take [.word "function"] ts with
    | none => pure (.arrow,false,← take [.lp] ts)
    | some ts =>
      let (g,ts) := star ts
      let name := take [.word (if g then "g" else "f")] ts
      pure (.expression name.isSome,g,← take [.lp] (name.getD ts))

def later : Nat → Tokens → Option (List String × Tokens)
  | _, ⟨.rp,_⟩ :: ts => some ([],ts)
  | n+1, ⟨.comma,_⟩ :: ⟨.word x,_⟩ :: ts => do
    let (xs,ts) ← later n ts
    return (x :: xs,ts)
  | _, _ => none

def parameters : Nat → List String → Tokens →
    Option (List String × String × Text × List String × Tokens)
  | n+1,rev,⟨.word x,_⟩ :: ⟨.comma,_⟩ :: ts => parameters n (x :: rev) ts
  | n+1,rev,⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ts => do
    let (units,ts) ← textToken (← take [.word "eval",.lp] ts)
    let (xs,ts) ← later n (← take [.rp] ts)
    return (rev.reverse,x,units,xs,ts)
  | _,_,_ => none

/-- ASI is admitted before the initial identifier of the external
client, only when it starts on a new line. In particular an unclosed
initializer cannot swallow the first call. -/
def close (w : Wrapper) (ts : Tokens) : Option Tokens := do
  match w with
  | .declaration => pure ts
  | .method => take [.rc,.semi] ts
  | .assigned | .initialized =>
    match ts with
    | ⟨.semi,_⟩ :: rest => pure rest
    | ⟨.word _,true⟩ :: _ => pure ts
    | _ => none

def callable (ts : Tokens) : Option (Callable × Tokens) := do
  let ts ← take [.word "var",.word "callCount",.eq,.number 0,.semi] ts
  let (w,ts) := wrapper ts
  let (asyn,ts) ← match take [.word "async"] ts with
    | some ts => do pure (true,← tight ts)
    | none => pure (false,ts)
  let (form,gen,ts) ← head w ts
  let (before,current,units,after,ts) ← parameters (ts.length+1) [] ts
  let f : Callable := ⟨form,asyn,gen,before,current,after,units⟩
  guard (valid f)
  let ts ← if form = .arrow then do take [.arrow] (← tight ts) else pure ts
  let ts ← take [.lc,.word "callCount",.eq,.word "callCount",.plus,.number 1,.semi,.rc] ts
  return (f,← close w ts)

end JsProof.Test262.AsyncEvalDefault
