import JModelArrayCoercionInvoke
import FlowClassEditRun
import FlowClassJoinRun
import FlowTypedJoinStringify

/-!
Array edits and array stringification share one effectful conversion
engine and one ordinary property evaluator. A toString lookup delegates
to the actual join, including its fallback and callability checks.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayConversionVM
open Objects Test262
open Test262.GeneratorMeta (V)
open Test262.ArrayCoercion (Memory Book inert conversions base offset joinOps dispatch
  joinFn chars commit)
open ArrayLengthVM (Run run_iff)
open Flow.Linear (machine effect sequence effect_of_implements fetch insist)
open Flow.Effect (Implements)
open Flow.Coercion (transform)

def present (i : ObjectId) (k : Key) : Job Bool :=
  .read fun h => (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun found =>
    .done (.normal found.isSome)

theorem present_effect (i k h) : effect (present i k) h = base.has h i k := by
  rw [present,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.lookup_iff i k _)]
  change _ = (Objects.search h i k h.nodes.length).map _
  cases Objects.search h i k h.nodes.length <;> rfl

def lookup : Flow.IndexSearch.Methods Book Empty Empty where
  box _ := .blocked "primitive receiver"
  get i k := get i k (.object i)
  has := present
  convert v := transform (Flow.PatternActions.number engine conversions v)
    (Outcome.map ArraySearch.truncate)

theorem lookup_ok : Flow.IndexSearch.Models machine lookup base := by
  refine ⟨fun _ => Implements.blocked _,?_,?_,?_⟩
  · intro i k h x t
    rw [Flow.Linear.runs_iff,lookup,gets]
    rfl
  · intro i k h x t
    rw [Flow.Linear.runs_iff,lookup,present_effect]
  · intro v
    exact Flow.ObjectEffect.map (Flow.PatternActions.number_iff
      (ops := conversions) conversion v) (Outcome.map ArraySearch.truncate)

def erase (i : ObjectId) (k : Key) : Job Bool :=
  .read fun h => fetch (h.node i) fun o =>
    match o.own k with
    | none => .done (.normal true)
    | some d => if d.configurable then .write (h.setNode i (o.erase k)) (.done (.normal true))
      else .done (.normal false)

theorem erased (i k h) : effect (erase i k) h = Deletion.remove h i k := by
  rw [erase,effect,Flow.Linear.lookup,Deletion.remove]
  apply Flow.Linear.continue_eq
  intro o
  cases o.own k with
  | none => rfl
  | some d => dsimp only; cases d.configurable <;> rfl

def edits : Flow.EditSchedule.Methods Book Empty Empty where
  base := lookup
  allocate _ _ := .blocked "no result-array allocation"
  create _ _ _ := .blocked "no result-array definition"
  put i k v := transform (put i k v) commit
  erase i k := transform (erase i k) commit

theorem edits_ok : Flow.EditSchedule.Models machine edits ArrayCoercion.ends := by
  refine ⟨lookup_ok,fun _ _ => Implements.blocked _,fun _ _ _ => Implements.blocked _,?_,?_⟩
  · intro i k v
    have step : Implements machine (put i k v)
        (fun h => Objects.set inert h i k v (.object i) h.nodes.length) := by
      intro h x t
      rw [Flow.Linear.runs_iff,puts]
    intro h x t
    exact Flow.ObjectEffect.map step commit
  · intro i k
    have step : Implements machine (erase i k) (fun h => Deletion.remove h i k) := by
      intro h x t
      rw [Flow.Linear.runs_iff,erased]
    intro h x t
    exact Flow.ObjectEffect.map step commit

def joinMethods : Flow.JoinSchedule.Methods Book Empty Empty :=
  ⟨lookup,Flow.PatternActions.text engine conversions⟩

theorem join_ok : Flow.JoinSchedule.Models machine joinMethods joinOps :=
  ⟨lookup_ok,fun v => Flow.PatternActions.text_iff (ops := conversions) conversion v⟩

def join (i : ObjectId) (sep : V) : Job V :=
  transform (Flow.JoinSchedule.invoke joinMethods (.object i) sep 16) (Outcome.map chars)

theorem joined (i sep) :
    Implements machine (join i sep) (fun h => ArrayCoercion.join h i sep) :=
  Flow.ObjectEffect.map (Flow.JoinSchedule.invoke_iff join_ok (.object i) sep 16) (Outcome.map chars)

def callJoin (f : V) : V → List V → Job V
  | .object i,args => insist (decide (f = .object joinFn) && args.isEmpty) (join i .undef)
  | _,_ => .blocked "invalid join receiver"

def route : Flow.JoinDispatch.Methods Book Empty Empty := ⟨lookup,callJoin⟩

theorem route_ok : Flow.JoinDispatch.Models machine route dispatch := by
  refine ⟨lookup_ok,?_⟩
  intro f self args h code t
  rw [Flow.Linear.runs_iff,route]
  dsimp only [dispatch]
  cases self with
  | primitive | symbol => rfl
  | object i =>
    rw [callJoin,Flow.Linear.test]
    dsimp only
    rw [effect_of_implements (joined i .undef)]

end JsProof.JSCert.Registered.ArrayConversionVM
