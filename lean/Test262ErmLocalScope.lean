import Test262ResourceEffectStep
import Test262ErmStackRead
import Test262RealmNames

/-!
The staging stack clients share fresh local environments and
ResourceEffect operations. Receiver references and method lookups are
resolved against the real stack prototype. A lexical callback name must
start with Test and be disjoint from the intrinsic and harness globals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLocal
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

abbrev lex := ErmStack.lex
abbrev tokens := ErmStack.Decode.take

/-- An unreachable environment record for one call. None of the admitted
    programs reads an uninitialized local or uses eval. Captured names
    select that record, independently of the corresponding global name. -/
def frame (k : Family) (names : List String) (h : World) : Option Frame := do
  let (i,t) := h.allocate {}
  let u ← ResourceEffect.declare i names t
  some ⟨{family := k,scope := i},u⟩

def runLocal (k : Family) (names : List String) (ops : List ResourceEffect.Op) (h : World) : Option Frame := do
  let first ← frame k names h
  ResourceEffect.run ops first

theorem local_trace {k names ops h f} (ok : runLocal k names ops h = some f) :
    ∃ t, frame k names h = some t ∧ ResourceEffect.Trace ops t f := by
  obtain ⟨t,created,steps⟩ := Assign.bind_some_iff.mp ok
  exact ⟨t,created,ResourceEffect.executed steps⟩

def stack (k : Family) := ResourceEffect.Op.variableDef "stack" (.stack k)
def useName (s : String) := ResourceEffect.Op.add "stack" "use" [.name s]

structure Resource where
  value : Nat
  returned : Nat
  deriving Repr, Lean.ToExpr

def Resource.literal (r : Resource) (k : Family) : ResourceEffect.Literal :=
  ⟨some ("value",num r.value),[.method k ⟨false,.result (num r.returned)⟩]⟩

def Resource.bind (r : Resource) (k : Family) (n : String) : ResourceEffect.Op :=
  .variableDef n (.init (.fresh (r.literal k)))

namespace Decode
abbrev word := ErmStack.Decode.word
abbrev message := ErmStack.Decode.message
abbrev boolean := ErmStack.Decode.boolean
abbrev Input := ErmStack.Decode.Input

def takeName (ts : Tokens) : Option (String × Tokens) := do
  let (s,t) ← word ts
  let 'T' :: 'e' :: 's' :: 't' :: _ := bytes s | none
  guard (!Realm.names.contains s)
  some (s,t)

def nat : Input Nat
  | ⟨.number n,_⟩::ts => do
    guard (n ≤ 65535)
    some (n,ts)
  | _ => none

def beginStack (k : Family) :=
  tokens [.word "let",.word "stack",.eq,.word "new",.word k.name,.lp,.rp,.semi]

def member (k : Family) : List Lexeme :=
  [.lb,.word "Symbol",.dot,.word (ResourceStack.disposeSymbol k),.rb]

def literal (k : Family) (name : String) (ts : Tokens) : Option (Resource × Tokens) := do
  let ts ← tokens [.word "const",.word name,.eq,.lc,.word "value",.colon] ts
  let (v,t) ← nat ts
  let t ← tokens ([.comma] ++ member k ++ [.lp,.rp,.lc,.word "return"]) t
  let ⟨_,false⟩ :: _ := t | none
  let (r,t) ← nat t
  let t ← tokens [.semi,.rc,.rc,.semi] t
  some (⟨v,r⟩,t)

def use (s : String) :=
  tokens [.word "stack",.dot,.word "use",.lp,.word s,.rp,.semi]

def dispose := tokens [.word "stack",.dot,.word "dispose",.lp,.rp,.semi]
def selfCall := tokens [.rc,.rp,.lp,.rp,.semi]
def namedIife (k : Family) (ts : Tokens) : Option Tokens := do
  let (_,t) ← takeName (← tokens [.lp,.word "function"] ts)
  beginStack k (← tokens [.lp,.rp,.lc] t)

def guardedCall (kind name called : String) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← tokens [.word "assert",.dot,.word kind,.lp,.word name,.comma,.lp,.rp] ts
  let ⟨.arrow,false⟩::rest := t | none
  let (x,t) ← word rest
  let (msg,t) ← message (← tokens [.lp,.rp,.comma] t)
  guard (x = called)
  some (msg,← tokens [.rp,.semi] t)
end Decode

end JsProof.Test262.ErmLocal
