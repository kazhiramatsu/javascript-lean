import Test262AsyncGeneratorRequestsBuffer
import Test262GeneratorMetaProbe

/-!
The assignment in the pinned rejection handler is intentional source
syntax. It returns the right-hand side, which is tested for truthiness.
The comparison does not assume the old message was already equal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncReentry
open Objects
open GeneratorMeta (resultObject key Store)

def shape (v : Objects.Value) (done : Bool) : List Bool :=
  let o := resultObject v done
  [(o.own (key "value")).isSome,(o.own (key "done")).isSome,
    decide (o.prototype = some GeneratorMeta.objectProto)]

theorem result_shape (v : Objects.Value) (done : Bool) :
    (resultObject v done).own (key "value") = some (.fresh v) ∧
    (resultObject v done).own (key "done") = some (.fresh (GeneratorMeta.flag done)) ∧
    shape v done = [true,true,true] := ⟨rfl,rfl,rfl⟩

/-- The two modeled objects are the harness prototype and the fresh
    Test262Error used as the reason for request zero. Its message property
    originates from the ordinary assignment in sta.js. -/
def errorHeap (text : Values.Text) : Store :=
  {extra := (),nodes := [{},{prototype := some 0,properties :=
    [(key "message",.fresh (.primitive (.text text)))]}]}

def write (s : Store) (text : Values.Text) : Option (Bool × Store) := do
  let (.normal true,t) ← Objects.set GeneratorMeta.poisonCall s 1 (key "message")
    (.primitive (.text text)) (.object 1) 1 | none
  pure (!Values.Text.truth text,t)

theorem assignment (old value : Values.Text) :
    Objects.Set GeneratorMeta.poisonCall (errorHeap old) 1 (key "message")
      (.primitive (.text value)) (.object 1) 1 (.normal true,errorHeap value) ∧
    write (errorHeap old) value = some (!Values.Text.truth value,errorHeap value) ∧
    Objects.Get GeneratorMeta.poisonCall (errorHeap value) 1 (key "message")
      (.object 1) 1 (.normal (.primitive (.text value)),errorHeap value) :=
  ⟨Objects.set_iff.mpr rfl,rfl,Objects.get_iff.mpr rfl⟩

theorem branch (old value : Values.Text) :
    write (errorHeap old) value = some (false,errorHeap value) ↔ value ≠ [] := by
  cases value with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (h rfl)
  | cons =>
    constructor
    · intro _ h; cases h
    · intro _;rfl

theorem empty_raises (old : Values.Text) :
    write (errorHeap old) [] = some (true,errorHeap []) := rfl

end JsProof.Test262.AsyncReentry
