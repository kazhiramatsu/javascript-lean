import FlowClassDefaultBind

/-! Install local bindings after initializers and model replacement
    of the real Array iterator using OrdinarySet and a read-back. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassDefault.DefaultFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Flow.Linear (isolate isolate_eq)

def value (m : Machine) : InitValue → Code V
  | .empty => .done .undef
  | .ordinary => ObjectBox.BoxFlow.record []
  | .number n => .done (num n)
  | .array n => fetch (Arrays.construct (some Brand.array.prototype) [num n])
    ObjectBox.BoxFlow.register
  | .descriptor x p => descriptor m x p
  | .bound .. => .blocked "binding needs a target class"

theorem value_effect (m x) :
    effect (value m x) m.heap = m.initValue x := by
  cases x with
  | ordinary => exact ObjectBox.BoxFlow.record_effect [] _
  | descriptor y p => exact descriptor_effect m y p
  | array n =>
    rw [value,Machine.initValue,Machine.array]
    cases Arrays.construct (some Brand.array.prototype) [num n] <;> rfl
  | _ => rfl

def letValue (name : String) (x : InitValue) : Script Unit :=
  .read fun m =>
  fetch (m.fresh name) fun _ =>
  (isolate m.heap (value m x)).bind fun r =>
  .write {m with heap := put r.2 name r.1} (.done ())

theorem let_effect (name x m) :
    effect (letValue name x) m = (do
      m.fresh name
      let (v,h) ← m.initValue x
      return {m with heap := put h name v} : Option Machine).map fun t => ((),t) := by
  rw [letValue,effect]
  cases m.fresh name with
  | none => rfl
  | some _ =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,isolate_eq,value_effect]
    cases m.initValue x <;> rfl

def init (name : String) : InitValue → Script Unit
  | .bound target args => bindClass name target args
  | x => letValue name x

theorem init_effect (name x m) :
    effect (init name x) m = (m.init name x).map fun t => ((),t) := by
  cases x with
  | bound target args =>
    rw [init,bind_effect,Machine.init.eq_def]
  | _ => exact let_effect name _ m

def setIterator (fn : ObjectId) : Code Unit :=
  let id := Brand.array.prototype
  .read fun h =>
  (Flow.OrdinaryAccess.set noCalls id iteratorKey (.object fn) (.object id) h.nodes.length).bind fun
    | .normal true => builtin id iteratorKey fn
    | _ => .blocked "rejected iterator override"

def poison (msg : Values.Text) : Script Unit :=
  .read fun m =>
  let (fn,h) := m.heap.allocate (ObjectBox.functionObject 0)
  .write {m with heap := h} <|
  (isolate h (setIterator fn)).bind fun r =>
    .write {m with heap := r.2,replaced := some (fn,msg)} (.done ())

theorem poison_effect (msg m) :
    effect (poison msg) m = (m.poison msg).map fun t => ((),t) := by
  rw [poison,effect,effect,sequence,isolate_eq,setIterator,effect,sequence,
    effect_of_implements (Flow.OrdinaryAccess.set_iff no_calls ..), Machine.poison]
  let (fn,h) := m.heap.allocate (ObjectBox.functionObject 0)
  dsimp only
  cases Objects.set plain.calls h Brand.array.prototype iteratorKey
      (.object fn) (.object Brand.array.prototype) h.nodes.length with
  | none => rfl
  | some r =>
    rcases r with ⟨⟨_|_⟩|_|_,t⟩
    · rfl
    · dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [builtin_effect]
      cases decide (ObjectBox.read t Brand.array.prototype iteratorKey = some (.object fn)) <;> rfl
    · rfl
    · rfl

end JsProof.Test262.ClassDefault.DefaultFlow
