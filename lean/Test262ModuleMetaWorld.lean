import Test262ModuleMetaObjects

/-!
Reads and calls resolve live binding locations. A call executes in the
module that declared the function, including calls through renamed imports.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleMeta
open ModuleLive

open Values

def address (s : World) (owner name : String) : Option Location := do
  let key : Location := ⟨owner,name⟩
  match ← slot key s.locals with
  | .indirect target => some target
  | .direct .. => some key

def lookup {α} (key : Location) : List (Location × α) → Option α
  | [] => none
  | (k,v)::rest => if key = k then some v else lookup key rest

-- Only the module linker supplies indirect locations. A declared var has
-- its ordinary undefined value until the initializer writes to its cell.
def read (s : World) (owner name : String) : Option Objects.Value := do
  let key ← address s owner name
  let some (.direct _ (some (.scalar .undef))) := slot key s.locals | none
  return (lookup key s.assigned).getD .undef

abbrev Result := Option (Objects.Value × World)

def current (s : World) (owner : String) : Objects.Value × World :=
  let (id,state) := ensure s.objects owner
  (.object id,{s with objects := state})

def call (s : World) (caller name : String) : Result := do
  let site ← address s caller name
  let returns ← lookup site s.functions
  let (v,t) := current s site.owner
  return (if returns then v else .undef,t)

theorem declared_context {s : World} {caller name} {site : Location}
    (found : address s caller name = some site)
    (returns : lookup site s.functions = some true) :
    call s caller name = some (current s site.owner) := by
  unfold call
  rw [found]
  change (lookup site s.functions >>= _) = _
  rw [returns]
  rfl

theorem imported_context {s : World} {caller name} {site : Location}
    (link : slot ⟨caller,name⟩ s.locals = some (.indirect site))
    (returns : lookup site s.functions = some true) :
    call s caller name = some (current s site.owner) := by
  apply declared_context _ returns
  unfold address
  dsimp only
  rw [link]
  rfl

theorem imported_value {s : World} {caller name} {site : Location} {v}
    (link : slot ⟨caller,name⟩ s.locals = some (.indirect site))
    (variableSlot : slot site s.locals = some (.direct true (some (.scalar .undef))))
    (assigned : lookup site s.assigned = some v) :
    read s caller name = some v := by
  have a : address s caller name = some site := by
    unfold address
    dsimp only
    rw [link]
    rfl
  unfold read
  rw [a]
  dsimp only [bind,Option.bind]
  rw [variableSlot,assigned]
  rfl

def inspectCurrent (s : World) (owner : String)
    (f : Objects.Object → Option Objects.Value) : Result := do
  let (id,state) := ensure s.objects owner
  let obj ← state.heap.node id
  return (← f obj,{s with objects := state})

def edit (s : World) (owner : String)
    (f : Objects.Object → Option Objects.Object) : Option World := do
  let (id,state) := ensure s.objects owner
  let obj ← state.heap.node id
  let result ← f obj
  return {s with objects := {state with heap := state.heap.setNode id result}}

theorem edit_retains_identity {s t : World} {owner f} (h : edit s owner f = some t) :
    cached owner t.objects.metadata = some (ensure s.objects owner).1 := by
  unfold edit at h
  dsimp only at h
  obtain ⟨o,_,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨out,_,h⟩ := Objects.Assign.bind_some_iff.mp h
  cases h
  exact save s.objects owner

end JsProof.Test262.ModuleMeta
