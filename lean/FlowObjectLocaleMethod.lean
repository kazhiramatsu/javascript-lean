import FlowObjectLocaleUser
import FlowClassTagDisplay

/-! The outer method lookup and inner toString call use nested
invocations. Object.prototype.toString may perform an additional
effectful symbol lookup, while Boolean.prototype.toString takes the
primitive receiver directly. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocaleComposition
open ObjectLocale
open Objects (ObjectId Object Key)
open GeneratorMeta (V key str flag)
open Flow.Linear (Code machine effect sequence require require_eq fetch lookup_eq continue_eq
  store store_trace store_iff)
open Flow.Effect (Implements)
variable {h t u : World} {v : V} {id : ObjectId} {args : List V}
  {strict helper locale : Bool} {source : Receiver} {p : ObjectLocale.Program}
open Flow.LocaleInvocation (Methods Models invoke invoke_iff)
open Flow.Linear (effect_of_implements)

def getter (i : Nat) (k : Key) (v : V) : Reply := .read fun h =>
  Flow.OrdinaryAccess.get fire i k v h.nodes.length

theorem getter_iff (i k v) :
    Implements machine (getter i k v) (fun h => get h i k v) := by
  intro h out t
  exact Flow.Runs.read_iff.trans (Flow.OrdinaryAccess.get_iff dispatches i k v h.nodes.length)

theorem reads : Flow.OrdinaryTag.Reads machine tags getter := getter_iff

def render (i : Nat) (v : V) (args : List V) : Reply :=
  require args.isEmpty <|
  if i == stringId then Flow.OrdinaryTag.showTag tags getter v
  else if i == boolStringId then
    match v with
    | .primitive (.flag b) => .done (.normal (str (if b then "true" else "false")))
    | _ => .blocked "Boolean receiver"
  else user i v args

theorem render_eq (i v args h) : effect (render i v args) h = stringCall h i v args := by
  unfold render stringCall
  rw [require_eq]
  apply continue_eq
  intro _
  cases i == stringId with
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,Flow.OrdinaryTag.show_effect reads]
  | false =>
    rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true]
    cases i == boolStringId with
    | true =>
      cases v with
      | primitive d => cases d <;> rfl
      | _ => rfl
    | false => exact user_eq ..

def inside : Methods State := ⟨getter,render⟩

theorem inside_ok : Models inside inner := by
  refine ⟨getter_iff,?_⟩
  intro i v args h out t
  rw [Flow.Linear.runs_iff]
  exact (congrArg (· = some (out,t)) (render_eq i v args h)).to_iff

def outside : Methods State :=
  ⟨getter,fun i v args =>
    if i == localeId then invoke inner inside v stringKey [] else render i v args⟩

theorem outside_ok : Models outside outer := by
  refine ⟨getter_iff,?_⟩
  intro i v args h out t
  dsimp only [outside,outer]
  cases i == localeId with
  | true => exact invoke_iff inside_ok v stringKey []
  | false => exact inside_ok.call i v args

def method (locale : Bool) (source : Receiver) : Reply := .read fun h =>
  require (ready h) <|
    let (v,t) := receiver h source
    .write t (match source with
    | .explicit _ => require locale (invoke inner inside v stringKey [])
    | _ => invoke outer outside v (if locale then localeKey else stringKey) [])

theorem method_eq (locale source h) :
    effect (method locale source) h = methodCall h locale source := by
  rw [method,effect,require_eq,methodCall]
  apply continue_eq
  intro _
  cases source with
  | explicit v =>
    rw [effect,require_eq]
    apply continue_eq
    intro _
    exact effect_of_implements (invoke_iff inside_ok v stringKey []) h
  | _ =>
    exact effect_of_implements (invoke_iff outside_ok _ _ _) _

theorem called_iff {out : Objects.Completion V} :
    Exec (method locale source) h out t ↔ Called h locale source (out,t) := by
  rw [Exec,Flow.Linear.trace_iff,method_eq,ObjectLocale.method_iff]

end JsProof.Test262.ObjectLocaleComposition
