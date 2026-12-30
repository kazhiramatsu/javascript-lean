import Test262HarnessRestore
import Test262HarnessArray

/-!
Only the intrinsic names needed by these Scripts are projected.
An empty literal actually inherits hasOwnProperty. Its own descriptor
is nevertheless absent. A present data property containing undefined
and an empty accessor remain different descriptors.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessVerify
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (asValue)
open HarnessArray (Decision)
open TryCatch (World)
open DescriptorScripts (readKey)

inductive Setup where
  | empty
  | data (n : Nat)
  | missing
  | numbers (a b : Datum)
  | diagnostic (n : Nat)
  deriving Lean.ToExpr

def realm : Store :=
  let inherited := key "hasOwnProperty"
  let root := ({} : Object).put inherited (.data (.object 1) true false true)
  let h : Store := ⟨[root,normalObject,normalObject],{}⟩
  DescriptorScripts.bindName h "Object" (.object 2)

def bind (h : Store) (name : String) (o : Object) : Store :=
  let (i,t) := h.allocate o
  DescriptorScripts.bindName t name (.object i)

def start : Setup → Option Store
  | .empty => some realm
  | .data n => some (bind realm "sample"
      (normalObject.put (key "foo") (.fresh (HarnessRestore.number n))))
  | .missing => do
    let (.normal (.object g),h) := DescriptorScripts.functionObject realm .empty normalObject | none
    let o := normalObject.put (key "bar") (.fresh .undef)
    return bind h "sample" (o.put (key "baz") (.accessor (some g) none true true))
  | .numbers a b =>
    let o := normalObject.put (key "a") (.fresh (.primitive a))
    some (bind realm "obj" (o.put (key "b") (.fresh (.primitive b))))
  | .diagnostic n => do
    let d := normalObject.put (key "value") (.fresh (HarnessRestore.number n))
    let (i,h) := realm.allocate normalObject
    let s ← HarnessProbe.define h i (key "prop") d
    return DescriptorScripts.bindName s.h "object" (.object s.id)

inductive Receiver where
  | ctor | literal | sample | obj | object
  deriving Lean.ToExpr

def Receiver.name : Receiver → String
  | .ctor => "Object"
  | .literal => ""
  | .sample => "sample"
  | .obj => "obj"
  | .object => "object"

def Receiver.load (h : Store) (r : Receiver) : Option (ObjectId × Store) := do
  if let .literal := r then return h.allocate normalObject
  let .object i ← DescriptorScripts.lookup h r.name | none
  return (i,h)

def Receiver.valid (x : Text) : Receiver → Bool
  | .ctor => x == ascii "JeanPaulSartre" || x == ascii "foo"
  | .literal => x == ascii "hasOwnProperty"
  | .sample => x == ascii "foo" || x == ascii "bar" || x == ascii "baz"
  | .obj => x == ascii "a" || x == ascii "b"
  | .object => x == ascii "prop"

theorem inherited_still_absent :
    (normalObject.own (key "hasOwnProperty")) = none ∧
    readKey (realm.allocate normalObject).2 (realm.allocate normalObject).1
      (key "hasOwnProperty") = some (.object 1,(realm.allocate normalObject).2) :=
  ⟨rfl,rfl⟩

end JsProof.Test262.HarnessVerify
