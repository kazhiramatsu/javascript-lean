import FlowClassYieldSpreadHome
import FlowClassOrdinaryGet
import FlowClassLinearFallback

/-! A hidden method is obtained through the public getter with the
    actual branded receiver. The getter checks its own function id
    and the private slot. An unbranded receiver cannot retrieve it. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)
open Classes.PrivateGenerator (Table dispatch)

def access (table : Table) : Flow.OrdinaryAccess.Dispatcher Classes.Memory Empty Empty :=
  fun getter receiver args =>
    match Classes.lookup getter table.getters,receiver,args with
    | some capture,.object target,[] =>
      .read fun h =>
        match Classes.findSlot h ⟨target,capture.owner,capture.label⟩ with
        | some (.method fn) => .done (.normal (.object fn))
        | _ => .done .typeError
    | _,_,_ => .done .typeError

theorem access_iff (table : Table) :
    Flow.OrdinaryAccess.Dispatches machine (access table) (dispatch table) := by
  intro getter receiver args h out t
  rw [Flow.Linear.runs_iff]
  change _ ↔ some (dispatch table getter receiver args h) = some (out,t)
  unfold access dispatch
  cases Classes.lookup getter table.getters with
  | none => rfl
  | some capture =>
    cases receiver with
    | object target =>
      cases args with
      | nil =>
        dsimp only [effect]
        cases Classes.findSlot h ⟨target,capture.owner,capture.label⟩ with
        | none => rfl
        | some slot => cases slot <;> rfl
      | cons _ _ => rfl
    | _ => rfl

def hidden (s : Hidden) (fn : ObjectId) : Code Store Unit :=
  .read fun h =>
  insist (decide (Classes.findSlot h s.address = some (.method fn))) <|
  fetch (Classes.nameKey s.owner.method) fun k =>
  (Flow.OrdinaryAccess.get (access (s.table fn)) s.receiver k
    (.object s.receiver) 2).bind fun
    | .normal (.object id) => insist (id == fn) (.done ())
    | _ => .blocked "private generator getter failed"

theorem hidden_effect (s fn h) :
    effect (hidden s fn) h = (s.read fn h).map fun t => ((),t) := by
  rw [hidden,effect,Hidden.read]
  cases decide (Classes.findSlot h s.address = some (.method fn))
  · rfl
  cases Classes.nameKey s.owner.method with
  | none => rfl
  | some k =>
    dsimp only [insist,guard,Option.pure_def,Option.bind_eq_bind,Option.bind_some,fetch]
    rw [ite_eq_left rfl,ite_eq_left rfl]
    dsimp only [Option.bind_some]
    rw [sequence,Flow.Linear.effect_of_implements
      (Flow.OrdinaryAccess.get_iff (access_iff (s.table fn)) ..)]
    cases Objects.get (dispatch (s.table fn)) h s.receiver k (.object s.receiver) 2 with
    | none => rfl
    | some pair =>
      rcases pair with ⟨status,t⟩
      cases status with
      | normal v =>
        cases v with
        | object id =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases (id == fn) <;> rfl
        | _ => rfl
      | _ => rfl

def select (b : Binding) : Code Store Unit :=
  match b.path with
  | .direct => .done ()
  | .property i key => .read fun h =>
    fetch (Classes.publicMethod h i key) fun fn => insist (fn == b.fn) (.done ())
  | .hidden s => hidden s b.fn

theorem select_effect (b h) :
    effect (select b) h = (b.select h).map fun t => ((),t) := by
  unfold select Binding.select
  cases b.path with
  | direct => rfl
  | hidden s => exact hidden_effect s b.fn h
  | property i key =>
    dsimp only [effect]
    cases Classes.publicMethod h i key with
    | none => rfl
    | some fn =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases (fn == b.fn) <;> rfl

end JsProof.Test262.YieldSpread.YieldFlow
