import ObjectArrayEditSetup

/-! The copy phase preserves holes. The move phase deletes a destination
when the corresponding source property is absent. Both use HasProperty
before Get, including for inherited values. The write, delete and create
operations are the strict forms which can complete abruptly. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayEdit

variable {S : Type}

def probe (ops : Ops S) (h : Heap S) (i k : Nat) :=
  ArraySearch.probe ops.base .indexOf h i k

def Action.perform (ops : Ops S) (h : Heap S) : Action → Option (Outcome S Unit)
  | .copy i target k j =>
    (probe ops h i k).bind fun out =>
      Outcome.bind out fun slot t =>
        match slot with
        | none => some (.normal (),t)
        | some v => ops.create t target j v
  | .move i k j =>
    (probe ops h i k).bind fun out =>
      Outcome.bind out fun slot t =>
        match slot with
        | none => ops.erase t i (Assign.indexKey j)
        | some v => ops.put t i (Assign.indexKey j) v
  | .erase i k => ops.erase h i (Assign.indexKey k)
  | .put i k v => ops.put h i (Assign.indexKey k) v
  | .resize i n => ops.put h i Assign.lengthKey (ArrayCallback.indexValue n)

variable {ops : Ops S} {h t u : Heap S} {i j k target : Nat} {x e : Value}

theorem absent (no : ops.base.has h i (Assign.indexKey k) = some (.normal false,t)) :
    probe ops h i k = some (.normal none,t) := by
  unfold probe ArraySearch.probe
  dsimp only
  rw [no]
  rfl

theorem present (yes : ops.base.has h i (Assign.indexKey k) = some (.normal true,t))
    (read : ops.base.get t i (Assign.indexKey k) = some (.normal x,u)) :
    probe ops h i k = some (.normal (some x),u) := by
  unfold probe ArraySearch.probe
  dsimp only
  rw [yes]
  dsimp only [Option.bind,Outcome.bind,ArraySearch.read]
  rw [read]
  rfl

theorem copy_hole (hole : probe ops h i k = some (.normal none,t)) :
    Action.perform ops h (.copy i target k j) = some (.normal (),t) := by
  rw [Action.perform,hole]
  rfl

theorem move_hole (hole : probe ops h i k = some (.normal none,t)) :
    Action.perform ops h (.move i k j) = ops.erase t i (Assign.indexKey j) := by
  rw [Action.perform,hole]
  rfl

theorem copy_value (found : probe ops h i k = some (.normal (some x),t)) :
    Action.perform ops h (.copy i target k j) = ops.create t target j x := by
  rw [Action.perform,found]
  rfl

theorem move_value (found : probe ops h i k = some (.normal (some x),t)) :
    Action.perform ops h (.move i k j) = ops.put t i (Assign.indexKey j) x := by
  rw [Action.perform,found]
  rfl

theorem probe_throws (failure : probe ops h i k = some (.throwValue e,t)) :
    Action.perform ops h (.copy i target k j) = some (.throwValue e,t) ∧
    Action.perform ops h (.move i k j) = some (.throwValue e,t) := by
  rw [Action.perform,Action.perform,failure]
  exact ⟨rfl,rfl⟩

end JsProof.Objects.ArrayEdit
