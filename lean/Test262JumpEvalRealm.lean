import Test262JumpEvalSyntax
import Test262GeneratorMetaGraph

/-!
The projected realm contains SyntaxError and its prototype. Allocate a new ordinary error only after decoding the complete eval argument and establishing a missing target. Host permission to compile strings is explicit in this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpEval
open GeneratorMeta (World Chain V link key hidden)

def realm : World := {
  helpers := .plain
  heap := ⟨[{properties := [link 1 false]},
    {properties := [hidden "constructor" (.object 0) true]}],()⟩
  slots := [(0,.ctor),(1,.plain)] }

def instanceObject : Objects.Object := {prototype := some 1}
def allocateError (h : World) := h.fresh .plain instanceObject

theorem fresh (h : World) :
    h.heap.node (allocateError h).1 = none ∧
    (allocateError h).2.heap.node (allocateError h).1 = some instanceObject ∧
    Chain (allocateError h).2.heap 1 (allocateError h).1 12 true ∧
    ∀ i o, h.heap.node i = some o → (allocateError h).2.heap.node i = some o :=
  ⟨Objects.Heap.allocate_fresh h.heap instanceObject,Objects.Heap.node_allocate h.heap instanceObject,
   .found (Objects.Heap.node_allocate h.heap instanceObject) rfl,
   fun _ _ old => Objects.Heap.allocate_preserves old instanceObject⟩

theorem syntaxInstance :
    (allocateError realm).2.instanceTest (.object (allocateError realm).1) 0 = some true ∧
    (allocateError realm).2.role 0 = .ctor ∧
    Objects.Get GeneratorMeta.poisonCall (allocateError realm).2.heap 0 (key "prototype")
      (.object 0) 12 (.normal (.object 1),(allocateError realm).2.heap) ∧
    Chain (allocateError realm).2.heap 1 (allocateError realm).1 12 true :=
  ⟨rfl,rfl,GeneratorMeta.data_get (h := (allocateError realm).2) rfl _,(fresh realm).2.2.1⟩

structure State where
  x : Nat := 0
  y : Nat := 0
  world : World := realm
  attempts : List Values.Text := []
  caught : List V := []
  failed : Nat := 0

def entering (code : Values.Text) (s : State) :=
  {s with world := (allocateError s.world).2,attempts := code::s.attempts}

def perform (caller : Context) (code : Values.Text) : TryFlow.Action State V := fun s => do
  let j ← decode code
  guard (invalid j (enterEval caller))
  pure (.thrown (.object (allocateError s.world).1),entering code s)

theorem abort {code j} (parsed : decode code = some j) (caller : Context) (s : State) :
    perform caller code s =
      some (.thrown (.object (allocateError s.world).1),entering code s) := by
  rw [perform,parsed]
  refine GeneratorMeta.repack rfl ?_
  refine GeneratorMeta.repack (x := ()) ?_ rfl
  unfold guard
  rw [ite_eq_left (isolated j caller)]
  rfl

theorem only_parsed {caller code s r} (hit : perform caller code s = some r) :
    ∃ j, Parsed code j ∧ invalid j (enterEval caller) = true ∧
      r = (.thrown (.object (allocateError s.world).1),entering code s) := by
  obtain ⟨j,read,ok⟩ := GeneratorMeta.unpack hit
  obtain ⟨_,_,last⟩ := GeneratorMeta.unpack ok
  exact ⟨_,decoded read,isolated _ _,(Option.some.inj last).symm⟩

end JsProof.Test262.JumpEval
