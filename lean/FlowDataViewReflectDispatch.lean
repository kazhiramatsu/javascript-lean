import FlowLinearSnapshot
import FlowClassOrdinaryGet
import FlowDataViewNewInstall
import Test262DataViewConstruct

/-!
Reflect.construct here supplies an ordinary or bound newTarget.
Only the offset conversion method and the prototype getter receive
calls. The state counts the getter read even on an abrupt path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewReflectComposition
open Objects Objects.DataViews Objects.DataViews.Construction Flow.Linear DataViewConstruct
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
variable {p : DataViewConstruct.Program} {h t : State} {resource strict host : Bool}
  {out : Except Fault Construction.View}


abbrev Reply := Objects.Completion Objects.Value

def act (a : Action) (resource : Bool) : Code State Reply :=
  .read fun h =>
    .write {h with extra.reads := h.extra.reads + 1} <|
      match a with
      | .raise => .done (.throwValue (.object exception))
      | .detach => .read fun t =>
        .write {t with extra.detached := true} (.done (.normal (.object defaultProto)))
      | .resize n yes no => .read fun t =>
        let (ok,block) := Resizable.resize buffer t.extra.block n resource
        .write {t with extra.block := block}
          (.read fun u => .write {u with extra.expected := if ok then yes else no}
            (.done (.normal .undef)))

theorem act_eq (a : Action) (resource : Bool) (h : State) :
    effect (act a resource) h = some (applyAction a resource h) := by
  cases a <;> rfl

def fire (p : DataViewConstruct.Program) (resource : Bool) : Dispatcher Region Empty Empty :=
  fun fn self args =>
    if fn = getter ∧ self = .object target ∧ args = [] then
      match p.target with
      | .getter a => act a resource
      | .write _ => .done .typeError
    else if fn = conversion ∧ self = .object offsetObject ∧ args = [] then
      .read fun h =>
        .write {h with extra.called := true}
          (.done (.normal (.primitive (.number (Values.Number.ofNat p.offset)))))
    else .done .typeError

theorem fire_eq (p : DataViewConstruct.Program) (resource : Bool) (fn self args) (h : State) :
    effect (fire p resource fn self args) h = some (dispatch p resource fn self args h) := by
  rw [fire,dispatch]
  split
  · cases p.target with
    | getter a => exact act_eq a resource h
    | write => rfl
  · split <;> rfl

theorem dispatches (p : DataViewConstruct.Program) (resource : Bool) :
    Dispatches machine (fire p resource) (dispatch p resource) := by
  intro fn self args h result t
  rw [runs_iff,fire_eq]

def query (p : DataViewConstruct.Program) (resource : Bool) (id : ObjectId) (key : Key)
    (fuel : Nat) : Code State (Option (Reply × State)) :=
  .read fun h => snapshot h (Flow.OrdinaryAccess.get (fire p resource) id key (.object id) fuel)

theorem query_eq (p : DataViewConstruct.Program) (resource : Bool) (id key fuel) (h : State) :
    effect (query p resource id key fuel) h =
      some (Objects.get (dispatch p resource) h id key (.object id) fuel,h) := by
  rw [query,effect,snapshot_eq,implementation_eq
    (Flow.OrdinaryAccess.get_iff (dispatches p resource) id key (.object id) fuel)]

theorem queried {id : ObjectId} {key : Key} {fuel : Nat} {v : Reply} {u : State} :
    Trace (query p resource id key fuel) h (some (v,t)) u ↔
      Get (dispatch p resource) h id key (.object id) fuel (v,t) ∧ h = u := by
  rw [Trace,trace_iff,query_eq,Option.some.injEq,Prod.mk.injEq,get_iff]

end JsProof.Test262.DataViewReflectComposition
