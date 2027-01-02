import FlowClassStringCreationBox

/-! The special case for a supplied symbol belongs to the direct call only. A failed conversion preserves the current heap and prevents the prototype read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.UnicodeSchedule
open Objects
open Linear (effect sequence machine Code fetch insist effect_of_implements)
open Linear.Gate (receiving)
open OrdinaryAccess (Dispatcher Dispatches get get_iff)
open Values (Text)
variable {S : Type} {r : Strings.Creation.Realm S} {f : Dispatcher S Empty Empty}
  {m : Coercion.Methods S Empty Empty}

open Objects.Strings.Creation (Input descriptive Realm)

def stringify (m : Coercion.Methods S Empty Empty) (ops : Strings.Ops S) (construct : Bool) :
    Input → Code (Heap S) (Objects.Completion Text)
  | .missing => .done (.normal [])
  | .supplied (.symbol i) d =>
    if construct then PatternActions.text m ops (.symbol i)
    else insist (Strings.allowed (descriptive d)) (.done (.normal (descriptive d)))
  | .supplied v _ => PatternActions.text m ops v

theorem stringify_effect {ops : Strings.Ops S} (ok : Coercion.Models machine m ops.conversion)
    (mode a h) :
    effect (stringify m ops mode a) h = Strings.Creation.convert ops h mode a := by
  cases a with
  | missing => rfl
  | supplied v d =>
    have usual := effect_of_implements (PatternActions.text_iff (ops := ops) ok v) h
    cases v with
    | symbol i =>
      cases mode
      · rw [stringify,Strings.Creation.convert]
        dsimp only [Strings.Creation.describe,insist,ite_false,Bool.false_eq_true]
        cases Strings.allowed (descriptive d) <;> rfl
      exact usual
    | _ => exact usual

def buildString (f : Dispatcher S Empty Empty) (r : Realm S)
    (mode : Bool) : Objects.Completion Text → Code (Heap S) (Objects.Completion Objects.Value)
  | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)
  | .normal s => if mode then boxText f r s else .done (.normal (.primitive (.text s)))

def createString (f : Dispatcher S Empty Empty) (m : Coercion.Methods S Empty Empty)
    (r : Realm S) (mode : Bool) (a : Input) :=
  (stringify m r.ops mode a).bind (buildString f r mode)

theorem creation_iff (reads : Dispatches machine f r.getter)
    (casts : Coercion.Models machine m r.ops.conversion) {mode a h out t} :
    Runs machine (createString f m r mode a) h out t ↔
      Strings.Creation.Executed r h mode a (out,t) := by
  rw [Linear.runs_iff,createString,← Strings.Creation.run_iff,Strings.Creation.run]
  suffices all : effect ((stringify m r.ops mode a).bind (buildString f r mode)) h =
      (Strings.Creation.convert r.ops h mode a).bind (Strings.Creation.finish r mode) by rw [all]
  apply receiving (stringify_effect (ops := r.ops) casts mode a h)
  intro status u
  cases status with
  | normal s =>
    cases mode
    · rfl
    exact boxText_effect reads s u
  | _ => rfl

theorem conversion_error (casts : Coercion.Models machine m r.ops.conversion)
    {mode a h u e} (stop : Strings.Creation.Converted r.ops h mode a (.throwValue e,u)) :
    Runs machine (createString f m r mode a) h (.throwValue e) u := by
  exact Runs.bind_iff.mpr ⟨.throwValue e,u,Linear.runs_iff.mpr
    ((stringify_effect (ops := r.ops) casts mode a h).trans
      (Strings.Creation.convert_iff.mpr stop)),.done⟩

end JsProof.Flow.UnicodeSchedule
