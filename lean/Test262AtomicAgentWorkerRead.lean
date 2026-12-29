import Test262AtomicAgentExpand

/-!
Recognize the entire generated worker script. Only closed callback bodies with the expected shared view, counter, report calls and exit are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

open AsyncFromSync (take tight textToken)
open AtomicWaitGate (Poison Declarations operand)

def View.name (v : View) := v.layout.name
def View.ctor (v : View) := if v.layout.big then "BigInt64Array" else "Int32Array"
def View.literal (v : View) (i : Nat) : Lexeme :=
  if v.layout.big then .word (toString i ++ "n") else .number i

def thrower (hook : Poison) (ctor : String) : Read Text := fun t => do
  let t ← take [.word "const",.word hook.name,.eq,.lc] t
  let t ← if hook = .primitive then
    take [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] t
    else take [.word "valueOf"] t
  let t := match t with
    | ⟨.colon,_⟩::⟨.word "function",_⟩::tail => tail
    | _ => t
  let t ← take [.lp,.rp,.lc,.word "throw"] t
  let t ← take [.word "new",.word ctor,.lp] (← tight t)
  let (message,t) ← textToken t
  pure (message,← take [.rp,.semi,.rc,.rc,.semi] t)

def paired (native : Bool) : Read Bindings := fun t => do
  let ctor := if native then "Error" else "Test262Error"
  let (a,t) ← thrower .valueOf ctor t
  let (b,t) ← thrower .primitive ctor t
  guard (some a = Poison.valueOf.reason .both)
  let defs := if some b = Poison.primitive.reason .both then Declarations.both else .sameMessage
  guard (some b = Poison.primitive.reason defs)
  pure (⟨defs,native⟩,t)

def bindings : Read Bindings
  | ⟨.word "const",line⟩::tail =>
    let t := ⟨.word "const",line⟩::tail
    paired true t <|> paired false t
  | t => some (⟨.none,false⟩,t)

def trial (async : Bool) (v : View) (id : String) : Read Trial := fun t => do
  let method := if async then "waitAsync" else "wait"
  let t ← take [.word "try",.lc,.word "Atomics",.dot,.word method,.lp,.word v.name] t
  let (index,t) ← operand (← take [.comma] t)
  let (expected,t) ← operand (← take [.comma] t)
  let (timeout,t) ← operand (← take [.comma] t)
  let t ← take [.rp,.semi,.rc,.word "catch",.lp,.word "error",.rp,.lc] t
  let (s,t) ← textToken (← take [.word id,.eq] t)
  let (status,t) ← match t with
    | ⟨.plus,_⟩::more => do
      guard async
      pure (Status.named s,← take [.word "error",.dot,.word "name"] more)
    | _ => some (.literal s,t)
  pure (⟨index,expected,timeout,status⟩,← take [.semi,.rc] t)

def raising (async : Bool) (v : View) (env : Bindings) : Read Body := fun t => do
  let t ← take [.word "let",.word "status1",.eq,.str [],.semi] t
  let t ← take [.word "let",.word "status2",.eq,.str [],.semi] t
  let (a,t) ← trial async v "status1" t
  let (b,t) ← trial async v "status2" t
  let t ← take [.word "status1",.rp,.semi] (← host "report" t)
  let t ← take [.word "status2",.rp,.semi] (← host "report" t)
  pure (.raises env a b,t)

def workerCall (v : View) (op : String) (t : Tokens) := do
  let t ← host "report" t
  take [.word "Atomics",.dot,.word op,.lp,.word v.name,.comma,.number 0,.comma] t

def storing (async : Bool) (v : View) : Read Body := fun t => do
  let t ← take [v.literal 42,.rp,.rp,.semi] (← workerCall v "store" t)
  let t ← workerCall v (if async then "waitAsync" else "wait") t
  let t ← take [v.literal 0,.rp] t
  let t ← if async then take [.dot,.word "value"] t else some t
  pure (.store,← take [.rp,.semi] t)

def fractional : Read Body := fun t => do
  let t ← take [.number 44,.comma,.number 200,.rp,.rp,.semi] (← workerCall .cells "wait" t)
  let t ← take [.tenths 251 4,.comma,.number 200,.rp,.rp,.semi] (← workerCall .cells "wait" t)
  pure (.fractional,t)

def receive (async : Bool) (v : View) : Read Body := fun t => do
  let (env,t) ← bindings t
  let t ← take [.word "function",.lp,.word "sab",.rp,.lc] (← host "receiveBroadcast" t)
  let t ← take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,.word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number 1] t
  let t ← take [.comma,v.literal 1,.rp,.semi] t
  let (body,t) ← match t with
    | ⟨.word "let",_⟩::_ => raising async v env t
    | _ =>
      match env.definitions with
      | .none => storing async v t <|> fractional t <|> some (.leave,t)
      | _ => none
  pure (body,← take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t))

def child (async : Bool) (v : View) (code : Text) : Option Body := do
  let ts ← scanWorker code
  let (body,[]) ← receive async v ts | none
  pure body

theorem child_read (ok : child async v code = some body) :
    (∀ u ∈ code, u < 128) ∧ ∃ ts,
      Numeral.Scanner.Stream.Scanned part false (code.map Char.ofNat) ts ∧
      receive async v ts = some (body,[]) := by
  obtain ⟨ts,scan,ok⟩ := unpack ok
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact ⟨(worker_scanned scan).1,ts,(worker_scanned scan).2,read⟩

end JsProof.Test262.AtomicAgent
