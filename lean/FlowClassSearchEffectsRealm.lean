import FlowClassSearchInput
import FlowClassSearchWrite
import Test262SearchEffectsRealm

/-! The base realm is a shared component. Its writes cannot erase
    recorded calls, installed methods, constructor data or exceptions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchEffects.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset)
open Flow.Linear.Gate (allow found)

abbrev Code := Flow.Linear.Code Realm
abbrev ResultCode (A : Type) := Code (Objects.Completion A)

def base : Flow.Linear.Cell Realm SearchScripts.Realm where
  get := project
  put := merge
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

theorem shared {A : Type} {p : SearchScripts.SearchFlow.Code A} {h : Realm} {x}
    (compiled : effect p (project h) = x) :
    effect (base.embed p) h = lifted h x := by
  rw [Flow.Linear.Cell.embedded]
  change (effect p (project h)).map _ = _
  rw [compiled]
  rfl

def term (a : Term) : Code V := base.embed (SearchScripts.SearchFlow.term a)

theorem term_effect (a h) : effect (term a) h = evalTerm h a :=
  shared (SearchScripts.SearchFlow.term_effect a (project h))

def close (b : Body) : Code ObjectId := emit fun h => register h b

def hooks (o : Object) : Methods → Code V
  | [] => emit fun h => let (i,t) := h.allocate o; (.object i,t)
  | (kind,p)::rest => (close (.simple p)).bind fun i =>
      hooks (o.put kind.key (.fresh (.object i))) rest

theorem hooks_effect (o methods h) :
    effect (hooks o methods) h = some (hookObject h o methods) := by
  induction methods generalizing o h with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨kind,p⟩ := pair
    rw [hooks,sequence,close,Flow.Linear.emit_effect,hookObject]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    exact ih ..

def childInput : Code V :=
  .read fun h => fetch h.extra.constructorProto fun proto =>
    let (i,t) := h.allocate {prototype := some proto}
    .write {t with extra := {t.extra with children := i :: t.extra.children}} (.done (.object i))

def item : Item → Code V
  | .term a => term a
  | .methods methods => hooks SearchScripts.plain methods
  | .function =>
    (close (.simple ⟨[],.normal (.scalar (.constant .undef))⟩)).bind fun i => .done (.object i)
  | .child => childInput

theorem item_effect (a h) : effect (item a) h = a.eval h := by
  cases a with
  | term t => exact term_effect t h
  | methods ms => exact hooks_effect _ ms h
  | function => rfl
  | child =>
    rw [item,childInput,effect,Item.eval,child]
    apply Reads.visit
    intro _
    rfl

end JsProof.Test262.SearchEffects.HookFlow
