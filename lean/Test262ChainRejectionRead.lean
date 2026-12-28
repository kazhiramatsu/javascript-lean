import Test262ChainRejectionHistory

/-! Read both prototype writes and the two independently chosen members before Await. The script must consume every token, including the asyncTest registration. -/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ChainRejection
open GeneratorMeta (V key num ascii str)
open Objects (Object ObjectId Heap)
open Values (Datum)
open AsyncEdge (Op Driver Transition)
open ChainAwait (Store)

open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

def lex := Optional.lex

namespace Read

def nat : Reader Nat := fun ts => do
  let (n,t) ← numberToken ts
  guard (n < 1000000)
  return (n,t)

def finish : Reader Datum := fun ts => do
  let (d,t) ← ValueChoice.Read.data (← take [.comma] ts)
  let t ← match t with
    | ⟨.comma,_⟩ :: u => Prod.snd <$> textToken u
    | _ => pure t
  pure (d,← take [.rp,.semi] t)

def argument (base field : String) : Reader Datum := fun ts => do
  let t ← ChainFlow.Read.head ts
  finish (← take [.word "await",.word base,Optional.link,.word field] t)

def selected : Reader String
  | ⟨.word x,_⟩ :: t => if x = "x" ∨ x = "y" then some (x,t) else none
  | _ => none

def access (property method : String) : Reader (Nat × String × Datum) := fun ts => do
  let t ← take [.word "Promise",.dot,.word "prototype",.dot,.word property,.eq] ts
  let (n,t) ← nat t
  let t ← take [.semi,.word "var",.word "res",.eq,.word "await",.word "Promise",.dot,
    .word method,.lp,.word "undefined",.rp,Optional.link] t
  let (field,t) ← selected t
  let (d,t) ← finish (← take [.word "res"] (← ChainFlow.Read.head (← take [.semi] t)))
  return ((n,field,d),t)

def script : Reader Program := fun ts => do
  let t ← take [.word "const",.word "a",.eq,.word "undefined",.semi,
    .word "const",.word "c",.eq,.lc,.word "d",.colon,.word "Promise",.dot,
    .word "resolve",.lp] ts
  let (init,t) ← nat t
  let t ← AsyncFromSync.start "async" (← take [.rp,.rc,.semi] t)
  let t ← take [.word "function",.word "checkAssertions",.lp,.rp,.lc] t
  let (a,t) ← argument "a" "b" t
  let (d,t) ← argument "c" "d" t
  let ((x,xRead,ex),t) ← access "x" "resolve" t
  let ((y,yRead,ey),t) ← access "y" "reject" t
  let t ← take [.word "c",.dot,.word "e",.eq,.word "Promise",.dot,.word "resolve",.lp] t
  let (last,t) ← nat t
  let (e,t) ← argument "c" "e" (← take [.rp,.semi] t)
  let t ← take [.rc,.word "asyncTest",.lp,.word "checkAssertions",.rp,.semi] t
  pure (⟨init,a,d,x,xRead,ex,y,yRead,ey,last,e⟩,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,read,ok⟩ := GeneratorMeta.unpack ok
    cases tail with
    | nil => cases ok; exact read
    | cons => cases ok
  · exact fun read => GeneratorMeta.repack read rfl

end JsProof.Test262.ChainRejection
