import Test262FunctionNewRealm
import ObjectPlainReceiver
import Test262EnumerateOwnFlagRead

/-! Fresh ordinary function and prototype using the shared allocation.
The only dynamic body is fixed to a single literal return. It is
compiled with no parameters and never called. Static bodies are also
never called. A numeric own property is assigned with ordinary Set. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionDescriptor
open Objects Values
open EnumerateOwnFlag (standard hooks)
open Assignments (ascii)

inductive Source where
  | expression (binding : String) (index : Nat) (value : Text)
  | constructor
  deriving Repr, Lean.ToExpr

def Source.dynamic : Source → Bool
  | .constructor => true
  | _ => false

def Source.inferredName : Source → String
  | .constructor => "anonymous"
  | .expression binding .. => binding

def Source.arity : Source → Nat
  | .constructor => 0
  | .expression .. => 2

def seed : Heap Unit := ⟨[standard,{prototype := some 0},{},{},{},{}],()⟩

def Source.pair (s : Source) := FunctionNew.ordinary seed s.inferredName s.arity

def Allocated (s : Source) : Prop :=
  let i := s.pair.1
  let p := seed.nodes.length
  let h := s.pair.2
  i = p + 1 ∧ seed.node p = none ∧ seed.node i = none ∧
  h.node p = some (FunctionNew.ordinaryPrototype i) ∧
  ∃ f, h.node i = some f ∧
    f.own (.string (ascii "prototype")) = some (.data (.object p) true false false) ∧
    f.own (.string (ascii "length")) = some (.data (GeneratorMeta.num s.arity) false false true) ∧
    f.own (.string (ascii "name")) = some (.data (GeneratorMeta.str s.inferredName) false false true)

theorem allocated (s : Source) : Allocated s := by
  obtain ⟨id,protoFresh,fresh,proto,fn,_⟩ :=
    FunctionNew.pair seed s.inferredName s.arity
  have ⟨_,metadata⟩ :=
    FunctionNew.metadata s.pair.1 s.inferredName s.arity seed.nodes.length
  exact ⟨id,protoFresh,fresh,proto,_,fn,metadata⟩

def init (s : Source) : Option (Heap Unit) :=
  let (i,h) := s.pair
  match s with
  | .expression _ n v =>
    PlainReceiver.wrote hooks.call h i (Assign.indexKey n) (.primitive (.text v)) 4
  | .constructor => some h

def Entered (s : Source) (t : Heap Unit) : Prop :=
  let (i,h) := s.pair
  match s with
  | .expression _ n v =>
    Set hooks.call h i (Assign.indexKey n) (.primitive (.text v)) (.object i) 4 (.normal true,t)
  | .constructor => h = t

theorem entered {s t} (ok : init s = some t) : Entered s t := by
  cases s with
  | expression => exact PlainReceiver.wrote_iff.mp ok
  | constructor => exact Option.some.inj ok

end JsProof.Test262.FunctionDescriptor
