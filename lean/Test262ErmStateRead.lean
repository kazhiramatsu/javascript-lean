import Test262ErmStateAwait
import Test262ErmOrderRead

/-!
Read the awaited value or a pair of direct getter assertions in distinct nested functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmState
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
open ErmLocal (Resource)
open ResourceEffect.Jobs (seed tick Step)

namespace Decode
open ErmLocal (tokens)
open ErmLocal.Decode (beginStack use literal takeName)
open ErmClosed.Decode (asyncHead harness close)

def introCall (ts : Tokens) : Option (String × Tokens) := do
  let (name,t) ← takeName (← asyncHead ts)
  let t ← beginStack .async (← tokens [.lp,.rp,.lc] t)
  pure (name,t)

def returnCall (name : String) :=
  tokens [.rc,.semi,.word "await",.word name,.lp,.rp,.semi]

def empty (name : String) (ts : Tokens) : Option Program := do
  let t ← tokens [.word "assert",.dot,.word "sameValue",.lp,.word "await",.word "stack",
    .dot,.word "disposeAsync",.lp,.rp,.comma,.word "undefined",.rp,.semi] ts
  let [] ← tokens [.rc,.rp,.semi] (← returnCall name t) | none
  pure .empty

def resource (name : String) (wait : Bool) (ts : Tokens) : Option (Resource × Bool × Tokens) := do
  let (r,t) ← literal .async "disposable" ts
  let t ← use "disposable" t
  let t ← if wait then close t else some t
  let (flag,t) ← ErmOrder.Decode.assertion "stack" t
  pure (r,flag,← returnCall name t)

def body (ts : Tokens) : Option Program := do
  let (name,t) ← introCall (← harness ts)
  match t with
  | ⟨.word "assert",_⟩::_ => empty name t
  | _ =>
    let (x,b,t) ← resource name true t
    let (other,t) ← introCall t
    guard (name ≠ other)
    let (y,d,t) ← resource other false t
    let [] ← tokens [.rc,.rp,.semi] t | none
    pure (.getters x b y d)
end Decode

abbrev parse := Decode.body

end JsProof.Test262.ErmState
