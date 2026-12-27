import Test262PromiseLiftHeap

/-!
ES2025 SpeciesConstructor with an explicit heap and the admitted constructor identities. A poison getter preserves its effects and interrupts the lookup. Undefined and null have different fallback behavior for constructor and species.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
open Objects (ObjectId Key)

def defaultCtor : Val := .object native

def constructor (id : ObjectId) :=
  id == native || id == subclass || id == fails || id == ordinary ||
    id == carrier || id == initialArg || id == otherArg || id == original || id == thenableCtor

def select (s : Val) (h : Heap) : ResultOf Val :=
  match s with
  | .primitive .null | .primitive .undef => some (.normal defaultCtor,h)
  | .object id =>
    if constructor id then some (.normal s,h) else some (.typeError,h)
  | _ => some (.typeError,h)

def choose (c : Val) (h : Heap) : ResultOf Val :=
  match c with
  | .primitive .undef => some (.normal defaultCtor,h)
  | .object id => resume (read h id speciesKey c) select
  | _ => some (.typeError,h)

def species (h : Heap) (id : ObjectId) (receiver : Val) : ResultOf Val :=
  resume (read h id ctorKey receiver) choose

theorem undefined_default (h : Heap) :
    choose undef h = some (.normal defaultCtor,h) ∧
    choose (.primitive .null) h = some (.typeError,h) ∧
    select undef h = some (.normal defaultCtor,h) ∧
    select (.primitive .null) h = some (.normal defaultCtor,h) := ⟨rfl,rfl,rfl,rfl⟩

theorem chosen (id : ObjectId) (h : Heap) (yes : constructor id = true) :
    select (.object id) h = some (.normal (.object id),h) := by
  rw [select,yes]
  rfl

theorem invalid_species (id : ObjectId) (h : Heap) (bad : constructor id = false) :
    select (.object id) h = some (.typeError,h) := by
  rw [select,bad]
  rfl

theorem species_sequence (h a b : Heap) (base id : ObjectId) (v s : Val)
    (c : read h base ctorKey v = some (.normal (.object id),a))
    (descriptor : read a id speciesKey (.object id) = some (.normal s,b)) :
    species h base v = select s b := by
  rw [species,c]
  change resume (read a id speciesKey (.object id)) select = _
  rw [descriptor]
  rfl

theorem species_error (h t : Heap) (id : ObjectId) (v e : Val)
    (get : read h id ctorKey v = some (.throwValue e,t)) :
    species h id v = some (.throwValue e,t) := by
  rw [species,get]
  rfl

theorem species_access_error (h a b : Heap) (base id : ObjectId) (v e : Val)
    (c : read h base ctorKey v = some (.normal (.object id),a))
    (descriptor : read a id speciesKey (.object id) = some (.throwValue e,b)) :
    species h base v = some (.throwValue e,b) := by
  rw [species,c]
  change resume (read a id speciesKey (.object id)) select = _
  rw [descriptor]
  rfl

end JsProof.Test262.PromiseLift
