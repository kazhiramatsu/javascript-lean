import Test262ForInAccumulateMatrix

/-!
Replacing a function's writable prototype property changes the
prototype used when allocating the receiver. The constructor writes
two own properties. The own hint hides the inherited data property
without suppressing a different inherited name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInAccumulate
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (num)
open ForInReturn (Trace Body Outcome)
open ForInEval (visit State fetch)
open Objects.ForIn (start)

structure Fields where
  prop : Nat
  own : Text
  feat : Nat
  inherited : Text
  deriving Lean.ToExpr

def prototype (v : Fields) :=
  ForInOrder.literal {prototype := some 2}
    [(ascii "feat",num v.feat),(ascii "hint",ForInScope.text v.inherited)]

def constructor :=
  ({prototype := some 5} : Objects.Object).put (key "prototype") (.data (.object 4) true false false)

def base (v : Fields) : GeneratorMeta.Store :=
  ⟨[{},prototype v,{},constructor,{},{}],()⟩

def build (v : Fields) : Option GeneratorMeta.Store := do
  let (.normal _,h) ← Objects.strictSet ForInOrder.inert (base v) 3 (key "prototype")
    (.object 1) (.object 3) 3 | none
  let .object id ← fetch h 3 (ascii "prototype") | none
  let fresh := h.setNode 0 {prototype := some id}
  let h ← ForInOrder.write fresh (ascii "prop") (num v.prop)
  ForInOrder.write h (ascii "hint") (ForInScope.text v.own)

def instanceObject (v : Fields) :=
  ForInOrder.literal {prototype := some 1}
    [(ascii "prop",num v.prop),(ascii "hint",ForInScope.text v.own)]

def updated :=
  ({prototype := some 5} : Objects.Object).put (key "prototype") (.data (.object 1) true false false)

def factory (v : Fields) : GeneratorMeta.Store :=
  ⟨[instanceObject v,prototype v,{},updated,{},{}],()⟩

theorem initialized (v : Fields) : build v = some (factory v) := rfl

theorem shadow (v : Fields) :
    (instanceObject v).prototype = some 1 ∧
    fetch (factory v) 0 (ascii "hint") = some (ForInScope.text v.own) ∧
    fetch (factory v) 1 (ascii "hint") = some (ForInScope.text v.inherited) ∧
    fetch (factory v) 0 (ascii "feat") = some (num v.feat) := ⟨rfl,rfl,rfl,rfl⟩

def factoryHeap (v : Fields) : Option (Heap State) := do
  let h ← build v
  pure ⟨h.nodes,{}⟩

theorem own_first (v : Fields) : Objects.ForIn.Walk Objects.ForIn.still (factory v)
    (start 0) [ascii "prop",ascii "hint",ascii "feat"] (factory v) :=
  Objects.ForIn.run_iff.mp ⟨9,rfl⟩

end JsProof.Test262.ForInAccumulate
