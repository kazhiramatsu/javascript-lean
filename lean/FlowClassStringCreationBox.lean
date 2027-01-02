import FlowClassBoxing
import FlowClassStringConvert
import FlowClassSearchBind
import ObjectStringCreationBox

/-! String construction reads the live prototype, allocates a fresh exotic wrapper and only then records its primitive payload. -/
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

def prototype (f : Dispatcher S Empty Empty) (ctor : ObjectId) (k : Key) : Code (Heap S) ObjectId :=
  (get f ctor k (.object ctor) 3).bind fun
  | .normal (.object i) => .done i
  | _ => .blocked "expected an object-valued prototype"

theorem prototype_effect {call : Calls S} (ok : Dispatches machine f call)
    (keys : Strings.Factory.Keys) (h i) :
    effect (prototype f i keys.prototype) h = Strings.Factory.read call keys h i := by
  rw [prototype,Strings.Factory.read]
  apply receiving (effect_of_implements (get_iff ok i keys.prototype (.object i) 3) h)
  intro out t
  rcases out with (_|_|_) <;> try rfl
  rename_i v
  cases v <;> rfl

def boxText (f : Dispatcher S Empty Empty) (r : Strings.Creation.Realm S) (s : Text) :
    Code (Heap S) (Objects.Completion Objects.Value) :=
  (prototype f r.ctor r.keys.prototype).bind fun parent =>
  (ObjectWrapper.wrap ⟨0,fun _ => some parent,r.remember⟩ (.primitive (.text s))).bind fun
  | .normal i => .done (.normal (.object i))
  | _ => .blocked "failed to create a String object"

theorem boxText_effect (ok : Dispatches machine f r.getter) (s h) :
    effect (boxText f r s) h = Strings.Creation.box r h s := by
  rw [boxText,Strings.Creation.box]
  apply receiving (prototype_effect ok r.keys h r.ctor)
  intro parent t
  apply receiving (ObjectWrapper.wrap_effect ⟨0,fun _ => some parent,r.remember⟩
    (.primitive (.text s)) t)
  intro out u
  cases out <;> rfl

theorem boxText_iff (ok : Dispatches machine f r.getter) {s h i t} :
    Runs machine (boxText f r s) h (.normal (.object i)) t ↔ Strings.Creation.Boxed r h s i t := by
  rw [Linear.runs_iff,boxText_effect ok]
  constructor
  · intro hit
    obtain ⟨_,_,eq,boxed⟩ := Strings.Creation.boxed hit
    cases eq
    exact boxed
  exact Strings.Creation.Boxed.run

end JsProof.Flow.UnicodeSchedule
