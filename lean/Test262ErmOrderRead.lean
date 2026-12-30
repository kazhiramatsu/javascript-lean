import Test262ErmOrderPlan

/-!
The two log names are private lexical variables. All pushes and the outer comparison must use that same binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmOrder
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)

abbrev lex := ErmLocal.lex
namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (takeName word beginStack member nat use boolean message Input)
open ErmClosed.Decode (harness asyncHead)

def push (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← tokens [.word name,.dot,.word "push",.lp] ts
  let (n,t) ← nat t
  pure (n,← tokens [.rp] t)

def method (name log : String) (ts : Tokens) : Option (Method × Tokens) := do
  let t ← tokens [.word "const",.word name,.eq,.lc,.word "value",.colon] ts
  let (v,t) ← nat t
  let t ← tokens ([.comma] ++ member .async ++ [.lp,.rp,.lc]) t
  let (n,t) ← push log t
  pure (⟨v,n⟩,← tokens [.semi,.rc,.rc,.semi] t)

def dispose (name : String) (wait : Bool) := tokens
  ((if wait then [.word "await"] else []) ++
    [.word name,.dot,.word "disposeAsync",.lp,.rp,.semi])

def assertion (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← tokens [.word "assert",.dot,.word "sameValue",.lp,.word name,.dot,
    .word "disposed",.comma] ts
  let (b,t) ← boolean t
  let (_,t) ← message (← tokens [.comma] t)
  pure (b,← tokens [.rp,.semi] t)

def around (expr : Bool) (log : String) (ts : Tokens) : Option (Nat × Tokens) := do
  if expr then
    let t ← tokens [.word "stack",.dot,.word "defer",.lp,.lp,.rp] ts
    let ⟨.arrow,false⟩::t := t | none
    let (n,t) ← push log t
    pure (n,← tokens [.rp,.semi] t)
  else
    let t ← tokens [.word "stack",.dot,.word "adopt",.lp] ts
    let (n,t) ← nat t
    let t ← tokens [.comma,.word "function",.lp,.word "v",.rp,.lc,.word log,.dot,
        .word "push",.lp,.word "v",.rp,.rc,.rp,.semi] t
    pure (n,t)

def aroundBody (expr : Bool) (log : String) (ts : Tokens) : Option (Action × Tokens) := do
  let (n,t) ← around expr log ts
  let (m,t) ← method "disposable" log t
  let (z,t) ← around expr log (← use "disposable" t)
  pure (.around expr n m z,← dispose "stack" true t)

def pairBody (log : String) (ts : Tokens) : Option (Action × Tokens) := do
  let (x,t) ← method "firstDisposable" log ts
  let (y,t) ← method "secondDisposable" log t
  let t ← use "secondDisposable" (← use "firstDisposable" t)
  let move := match t with | ⟨.word "let",_⟩::_ => true | _ => false
  let t ← if move then
    tokens [.word "let",.word "newStack",.eq,.word "stack",.dot,.word "move",.lp,.rp,.semi] t
    else some t
  let name := if move then "newStack" else "stack"
  let (expected,t) ← assertion name (← dispose name move t)
  pure (.twice move expected x y,← dispose name move t)

def action (log : String) (ts : Tokens) : Option (Action × Tokens) := do
  match ts with
  | ⟨.word "const",_⟩::⟨.word "disposable",_⟩::_ =>
    let (m,t) ← method "disposable" log ts
    pure (.one m,← dispose "stack" true (← use "disposable" t))
  | ⟨.word "const",_⟩::_ => pairBody log ts
  | ⟨.word "stack",_⟩::⟨.dot,_⟩::⟨.word "defer",_⟩::_ => aroundBody true log ts
  | _ => aroundBody false log ts

def expected : Nat → Tokens → Option (List Nat × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let (v,t) ← nat ts
    match t with
    | ⟨.rb,_⟩::more => pure ([v],more)
    | ⟨.comma,_⟩::more =>
      let (vs,tail) ← expected n more
      pure (v::vs,tail)
    | _ => none

def program (ts : Tokens) : Option Program := do
  let (log,t) ← word (← tokens [.word "let"] (← harness ts))
  guard (log = "valuesNormal" ∨ log = "deferValuesNormal")
  let t ← tokens [.eq,.lb,.rb,.semi] t
  let (funName,t) ← takeName (← asyncHead t)
  let t ← beginStack .async (← tokens [.lp,.rp,.lc] t)
  let (a,t) ← action log t
  let t ← tokens [.rc,.semi,.word "await",.word funName,.lp,.rp,.semi,
    .word "assert",.dot,.word "compareArray",.lp,.word log,.comma,.lb] t
  let (values,t) ← expected 4 t
  let [] ← tokens [.rp,.semi,.rc,.rp,.semi] t | none
  some ⟨a,values⟩

end Decode
abbrev parse := Decode.program

end JsProof.Test262.ErmOrder
