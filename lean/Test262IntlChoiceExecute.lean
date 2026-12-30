import Test262IntlChoiceRealm

/-!
One executable projection. No assertion operands are arguments to
execute. The slot receives exactly the value from GetOption, then
resolvedOptions is invoked and the selected result property is read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlChoice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl.Options.Choice (Target Input getChoice remember resolve textValue Initialized)
open IntlConstruction (ops ctor proto objectProto calls)
abbrev Slots := Intl.Options.Choice.Slots

def execute (k : Target) (id : SymbolId) (v : Input)
    (brands : Intl.Slots) (slots : Slots) : Option (Outcome Unit V) := do
  let (.normal i,u) ← Intl.instanceAt (ops (realm k)) (fun _ => proto) ctor (realm k) | none
  let (.normal (.accepted chosen),_) ← getChoice k id v | none
  let ready := Intl.register brands i k.owner
  let fields := remember slots i k chosen
  let (.normal (.object fn),h) ← Objects.get calls u i (key methodName) (.object i) u.nodes.length | none
  guard (fn = methodId)
  let (.normal j,t) ← resolve k ready fields objectProto (.object i) h | none
  Objects.get calls t j k.property.name (.object j) 1

variable {k : Target} {v : Input} {expected : Text}

theorem returns (active : Ready k) (specified : Initialized k v expected)
    (id : SymbolId) (brands : Intl.Slots) (slots : Slots) :
    ∃ t, execute k id v brands slots = some (.normal (textValue expected),t) := by
  obtain ⟨_,t,_,done,_,_,_,_,read⟩ := (returned k expected brands slots).result
  refine ⟨t,?_⟩
  have method := get_iff.mp active.inherited
  rw [execute,active.constructed,specified.accepted]
  dsimp only [Bind.bind,Option.bind]
  rw [method]
  dsimp only [Bind.bind,Option.bind,guard,ite_true]
  rw [done]
  exact get_iff.mp (read calls)

theorem refute {other : Text} (active : Ready k) (specified : Initialized k v expected)
    (ne : other ≠ expected) (id : SymbolId) (brands : Intl.Slots) (slots : Slots) (t : Store) :
    execute k id v brands slots ≠ some (.normal (textValue other),t) := by
  obtain ⟨u,got⟩ := returns active specified id brands slots
  intro impossible
  have eq := got.symm.trans impossible
  cases eq
  exact ne rfl

end JsProof.Test262.IntlChoice
