import Test262JSONInspection

/-! A non-configurable slot cannot be removed, and the fresh, fully
configurable descriptor offered by CreateDataProperty is incompatible.
Maintain a ghost record of the operations that returned false. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONLocked
open Objects JSONReviver
open Values (Text)
open GeneratorMeta (V Store)

structure Refusal where
  holder : ObjectId
  key : Text
  attempted : V
  deriving DecidableEq

abbrev History := List Refusal

def record (entry : Refusal) (action : Reviver.Action History Bool) :
    Reviver.Action History Bool :=
  action.map fun out => match out with
  | (.normal false,t) => (.normal false,{t with extra := entry :: t.extra})
  | other => other

theorem frame (entry : Refusal) {action : Reviver.Action History Bool}
    {c h} (completed : action = some (c,h)) :
    ∃ t, record entry action = some (c,t) ∧ t.nodes = h.nodes ∧
      t.extra = (if c = .normal false then entry :: h.extra else h.extra) := by
  rw [completed]
  cases c with
  | normal status => cases status <;> exact ⟨_,rfl,rfl,rfl⟩
  | typeError | throwValue => exact ⟨_,rfl,rfl,rfl⟩

def tracked (source : Store) (call : Handler History) : Reviver.Ops History :=
  { ordinary source noGetters call with
    remove s i k := record ⟨i,k,.undef⟩ (Deletion.remove s i (.string k))
    createData s i k v := record ⟨i,k,v⟩ (data source s i k v) }

theorem free (source : Store) (call : Handler History) :
    Reviver.Independent (tracked source call) := fun _ _ _ _ _ => rfl

theorem create_denied {o : Object} {k : Key} {d : Descriptor}
    (own : o.own k = some d) (closed : d.configurable = false) (v : V) :
    Objects.Properties.define o k (.full (.fresh v)) = none := by
  rw [Objects.Properties.define,own,Objects.Properties.validate]
  cases d with
  | data old w e c | accessor g p e c =>
    change c = false at closed
    cases closed
    rfl

theorem denied {source : Store} {s : Heap History} {i key o d}
    (node : s.node i = some o) (own : o.own (.string key) = some d)
    (closed : d.configurable = false) (range : inRange source i o key = true)
    (call : Handler History) (v : V) :
    Reviver.update (tracked source call) i key v s =
      some (.normal false,{s with extra := ⟨i,key,v⟩ :: s.extra}) := by
  unfold Reviver.update
  by_cases remove : v = .undef
  · rw [ite_eq_left remove,remove]
    change record _ (Deletion.remove s i (.string key)) = _
    rw [Deletion.remove_iff.mpr (.locked node own closed)]
    rfl
  · rw [ite_eq_right remove]
    change record _ (data source s i key v) = _
    rw [data,node]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [range,create_denied own closed]
    rfl

def lock (source : Store) (s : Heap History) (i : ObjectId) (key : Text) :
    Option (Outcome History Unit) := do
  let o ← s.node i
  guard (inRange source i o key)
  match Objects.Properties.define o (.string key) {configurable := some false} with
  | none => return (.typeError,s)
  | some after => return (.normal (),s.setNode i after)

theorem locks_existing {source : Store} {s : Heap History} {i key o old}
    (node : s.node i = some o) (own : o.own (.string key) = some (.fresh old))
    (range : inRange source i o key = true) :
    ∃ after, lock source s i key = some (.normal (),s.setNode i after) ∧
      Objects.Properties.Applied o (.string key) {configurable := some false} after ∧
      after.own (.string key) = some (.data old true true false) := by
  let after := Objects.Properties.install o (.string key) (.data old true true false)
  have yes : Objects.Properties.define o (.string key) {configurable := some false} =
      some after := by
    rw [Objects.Properties.define,own]
    rfl
  refine ⟨after,?_,Objects.Properties.define_iff.mp yes,Objects.Properties.install_own _ _ _⟩
  rw [lock,node]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [range,yes]
  rfl

end JsProof.Test262.JSONLocked
