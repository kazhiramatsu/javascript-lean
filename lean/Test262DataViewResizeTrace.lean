import Test262DataViewResizeBounds

/-! One caught resize followed by a DataView operation outside the
catch. The input for the next step includes resize and write effects. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewResize
open Objects DataViews Resizable TypedArrayBrands

def Attempt.valid (x : Attempt) := decide (x.size ≤ 4096) && x.call.valid

structure Event where
  success : Bool
  changed : Block
  effect : Effect

def Event.after (e : Event) := e.effect.commit e.changed

def trial (s : Setup) (b : Block) (req : Attempt) (resources : Bool) : Option Event :=
  let change := resize bufferId b req.size resources
  (execute s change.2 req.call).bind fun effect => some ⟨change.1,change.2,effect⟩

structure Occurs (s : Setup) (b : Block) (req : Attempt) (resources : Bool)
    (e : Event) : Prop where
  index : toIndex (Values.Number.ofNat req.size) = .ok req.size
  resize : Resize bufferId b req.size resources (e.success,e.changed)
  call : Executes s e.changed req.call e.effect

variable {s : Setup} {b : Block} {req : Attempt} {resources : Bool} {e : Event}

theorem trial_iff (ok : req.valid = true) :
    trial s b req resources = some e ↔ Occurs s b req resources e := by
  rw [trial]
  dsimp only
  rw [Assign.bind_some_iff]
  constructor
  · rintro ⟨effect,completed,result⟩
    cases result
    exact ⟨exact_index (of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).1),
      resize_iff.mp rfl,execute_iff.mp completed⟩
  · intro done
    rw [resize_iff.mpr done.resize]
    exact ⟨e.effect,execute_iff.mpr done.call,rfl⟩

theorem Occurs.frame (done : Occurs s b req resources e) {id : ObjectId}
    (other : id ≠ bufferId) (i : Nat) :
    e.after.data id i = b.data id i :=
  (done.call.frame other i).trans (done.resize.frame other i)

theorem Occurs.shrunk (done : Occurs s b req resources e) (success : e.success = true)
    (small : req.size < s.endByte) (valid : req.call.agrees = true) :
    e.effect = .failed .bounds ∧ e.after = e.changed ∧ e.after.size = req.size := by
  have shrunk : Resize bufferId b req.size resources (true,e.changed) := success ▸ done.resize
  have size := shrunk.copied.2.2.1
  have bad : e.changed.size < s.endByte := size.symm ▸ small
  have eq := done.call.unique (blocked valid bad)
  rw [Event.after,eq]
  exact ⟨rfl,rfl,size⟩

theorem Occurs.refused (done : Occurs s b req resources e) (failed : e.success = false) :
    e.changed = b ∧ Executes s b req.call e.effect := by
  have old : Resize bufferId b req.size resources (false,e.changed) := failed ▸ done.resize
  exact ⟨old.refused.1,old.refused.1 ▸ done.call⟩

def equalValue (e : Event) (expected : Expected) : Bool :=
  match e.effect.reply with
  | .ok v => Properties.same v expected.eval
  | .error _ => false

theorem equalValue_iff {expected : Expected} :
    equalValue e expected = true ↔ e.effect.reply = .ok expected.eval := by
  rw [equalValue]
  cases result : e.effect.reply with
  | error _ => exact ⟨(fun bad => by cases bad),fun bad => by cases bad⟩
  | ok value => rw [Properties.same_iff,Except.ok.injEq]

def caught (e : Event) : Option ErrorName :=
  match e.effect.reply with
  | .ok _ => some .testError
  | .error .typeError => some .typeError
  | .error .rangeError => some .rangeError
  | .error (.thrown _) => none

def chosen (p : Program) (e : Event) := if e.success then p.resized else p.caught

theorem fallback (p : Program) (no : e.success = false) (returns : e.effect.reply = .ok v) :
    caught e = some (chosen p e) ↔ p.caught = .testError := by
  rw [caught,returns,chosen,no]
  exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩

end JsProof.Test262.DataViewResize
