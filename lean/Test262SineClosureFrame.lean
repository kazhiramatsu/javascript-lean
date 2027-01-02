import Test262SineClosureNumeric
import Test262LexicalDynamicState

/-!
Named expressions have private self-bindings with separate environments. The returned closure captures the callback by parameter value, never by leaking its private spelling. The mathematical function is a property of the original Math object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SineClosure
open Objects (Object ObjectId Heap Descriptor Get)
open GeneratorMeta (V key str num fn hidden ascii unpack repack)
open FunctionReturn (Frame Env enter fetch)
open FunctionNew (base ordinary ordinaryFunction deny)
open Compound.BinaryArithmetic (sum quotient)
open Values (Number Text)

abbrev Approx := Number → Number

/-- A conservative model of Math.sin. Only the finite, nonzero branch
delegates the implementation-approximated answer to the supplied function. -/
def sine (impl : Approx) (x : Number) : Number :=
  if x.isNaN || x.isZero then x else if x.isFinite then impl x else .nan

theorem exact_cases (impl : Approx) :
    sine impl .nan = .nan ∧ sine impl .posZero = .posZero ∧ sine impl .negZero = .negZero ∧
    sine impl .posInfinity = .nan ∧ sine impl .negInfinity = .nan :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem approximate (impl : Approx) {x} (finite : x.isFinite = true)
    (nonzero : x.isZero = false) : sine impl x = impl x := by
  have valid : x.isNaN = false := by
    cases x <;> first | rfl | cases finite
  rw [sine,valid,nonzero,finite]
  rfl

def wrap (n : Number) : V := .primitive (.number n)

def math : Object :=
  {prototype := some 0,properties := [hidden "sin" (.object 4) true]}

def builtins : Heap Unit :=
  let (_,h) := (base ()).allocate (fn 1 "sin" 1)
  (h.allocate math).2

structure HeapIds where
  factory : ObjectId
  callback : ObjectId
  returned : ObjectId
  memory : Heap Unit

def allocate : HeapIds :=
  let (a,h) := ordinary builtins "derivative" 2
  let (b,t) := ordinary h "sinx" 1
  let (c,u) := ordinary t "" 1
  ⟨a,b,c,u⟩

theorem allocated :
    allocate.factory = 7 ∧ allocate.callback = 9 ∧ allocate.returned = 11 ∧
    allocate.memory.node 7 = some (ordinaryFunction "derivative" 2 6) ∧
    allocate.memory.node 9 = some (ordinaryFunction "sinx" 1 8) ∧
    allocate.memory.node 11 = some (ordinaryFunction "" 1 10) ∧
    allocate.memory.node 4 = some (fn 1 "sin" 1) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def realm : Env := [("Math",.object 5),("__val",.undef)]
def privateScope (name : String) (id : ObjectId) : Env := (name,.object id)::realm

def wrapper (strict : Bool) (x : Number) :=
  enter strict ["x"] [wrap x] (privateScope "sinx" allocate.callback)

def factory (strict : Bool) (cb : ObjectId) (dx : Number) :=
  enter strict ["f","dx"] [.object cb,wrap dx] (privateScope "derivative" allocate.factory)

def returned (f : Frame) (x : Number) :=
  enter f.strict ["x"] [wrap x] (f.localNames ++ f.captured)

theorem names (strict : Bool) (x dx : Number) (cb : ObjectId) :
    let nested := returned (factory strict cb dx) x
    (wrapper strict x).get "sinx" = some (.object allocate.callback) ∧
    (wrapper strict x).get "derivative" = none ∧
    nested.get "derivative" = some (.object allocate.factory) ∧ nested.get "sinx" = none ∧
    nested.get "x" = some (wrap x) ∧ nested.get "f" = some (.object cb) ∧
    nested.get "dx" = some (wrap dx) ∧ fetch "sinx" realm = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def lookupMethod (s : Frame) : Option V := do
  let .object i ← s.get "Math" | none
  let o ← allocate.memory.node i
  let .data v .. ← o.own (key "sin") | none
  pure v

theorem method (strict : Bool) (x : Number) :
    lookupMethod (wrapper strict x) = some (.object 4) ∧
    Get deny allocate.memory 5 (key "sin") (.object 5) 1
      (.normal (.object 4),allocate.memory) :=
  ⟨rfl,Objects.get_iff.mpr rfl⟩

def invoke (impl : Approx) (strict : Bool) (callback : ObjectId) (x : Number) : Option Number := do
  if callback = 4 then pure (sine impl x) else
    guard (callback = allocate.callback)
    let f := wrapper strict x
    let .object id ← lookupMethod f | none
    guard (id = 4)
    let .primitive (.number input) ← f.get "x" | none
    pure (sine impl input)

theorem invoke_both (impl : Approx) (strict : Bool) (x : Number) :
    invoke impl strict allocate.callback x = some (sine impl x) ∧
    invoke impl strict 4 x = some (sine impl x) := ⟨rfl,rfl⟩

end JsProof.Test262.SineClosure
