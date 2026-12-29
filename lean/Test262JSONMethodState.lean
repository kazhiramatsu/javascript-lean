import Test262JSONMethodBody

/-! Project the enriched heap to the ordinary literal evaluator and
lift the updated bindings back into it. Conversion methods are fresh
own functions and the receiver is explicit at every call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONMethodState
open Objects
open Values (Text)
open GeneratorMeta (V ascii)
open JSONMethodBody (CallableExpr Code Exit Factory)
open JSONStringValue (Term)
open Reviver (Action)
open Objects.Assign (bind_some_iff)

structure Event where
  callee : ObjectId
  receiver : V
  args : List V

structure Info where
  facts : JSONStringRealm.Facts
  bodies : List (ObjectId × Code) := []
  calls : List Event := []
  error : Option ObjectId := none

abbrev State := Heap Info

def asPlain (s : State) : JSONStringRealm.State := ⟨s.nodes,s.extra.facts⟩
def extend (s : State) (t : JSONStringRealm.State) : State :=
  ⟨t.nodes,{s.extra with facts := t.extra}⟩

theorem retract (s : State) (t : JSONStringRealm.State) : asPlain (extend s t) = t := rfl

def ctorKey := Key.string (ascii "constructor")
def initial : State :=
  ⟨JSONStringRealm.initial.nodes ++ [(Reviver.fresh 0).put ctorKey
    (.data (.object 3) true false true),Reviver.fresh 0],
    {facts := JSONStringRealm.initial.extra}⟩

def record (s : State) (id : ObjectId) (v : V) (args : List V) : State :=
  {s with extra := {s.extra with calls := ⟨id,v,args⟩::s.extra.calls}}

def raise (s : State) : Outcome Info V :=
  let (id,t) := s.allocate (Reviver.fresh 2)
  (.throwValue (.object id),{t with extra := {t.extra with error := some id}})

def getter : Calls Info := fun i v args s => raise (record s i v args)

def isHarness (s : State) (id : ObjectId) : Bool :=
  decide (s.extra.error = some id) &&
    decide (s.node id = some (Reviver.fresh 2)) &&
    decide (s.node 2 = some ((Reviver.fresh 0).put ctorKey (.data (.object 3) true false true)))

def Harness (s : State) (id : ObjectId) :=
  s.extra.error = some id ∧ ∀ call,
    Get call s id ctorKey (.object id) 2 (.normal (.object 3),s)

theorem harness {s id} (ok : isHarness s id = true) : Harness s id := by
  obtain ⟨first,proto⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨origin,node⟩ := Bool.and_eq_true_iff.mp first
  refine ⟨of_decide_eq_true origin,?_⟩
  intro call
  apply get_iff.mpr
  rw [Objects.get,Objects.search,of_decide_eq_true node]
  dsimp only [Reviver.fresh]
  rw [Objects.search,of_decide_eq_true proto]
  rfl

def lookup (s : State) (i : ObjectId) : Option Code :=
  (s.extra.bodies.find? fun p => p.1 == i).map Prod.snd

def install (s : State) (code : Code) : ObjectId × State :=
  let id := s.nodes.length
  let t := extend s (JSONStringValue.addFunction (asPlain s)).2
  (id,{t with extra := {t.extra with bodies := (id,code)::t.extra.bodies}})

def setMethod (s : State) (i : ObjectId) (k : Key) (code : Code) : Option State := do
  let (id,t) := install s code
  let (.normal true,u) ← Objects.set getter t i k (.object id) (.object i) t.nodes.length | none
  return u

theorem written {s i k code u} (ok : setMethod s i k code = some u) :
    let (id,t) := install s code
    Set getter t i k (.object id) (.object i) t.nodes.length (.normal true,u) := by
  generalize pair : install s code = data
  obtain ⟨id,t⟩ := data
  rw [setMethod,pair] at ok
  obtain ⟨⟨result,after⟩,step,ok⟩ := bind_some_iff.mp ok
  cases result with
  | normal b =>
    cases b with
    | true => cases ok; exact set_iff.mpr step
    | false => cases ok
  | _ => cases ok

def literal (s : State) (expr : Term) : Option (V × State) := do
  let (v,t) ← JSONStringValue.evaluate (asPlain s) expr
  return (v,extend s t)

def expression (s : State) : CallableExpr → Option (V × State)
  | .term expr => literal s expr
  | .fn code =>
    let (id,t) := install s code
    some (.object id,t)
  | .object key value => do
    guard (key != ascii "__proto__")
    let (v,t) ← expression s value
    let (i,u) := t.allocate (Reviver.create 0 (.string key) v)
    return (.object i,u)
  | .getter key =>
    let (id,t) := install s (.always .fail)
    let (i,u) := t.allocate ((Reviver.fresh 0).put (.string key) (.accessor (some id) none true true))
    some (.object i,u)

def build (s : State) (factory : Factory) : Option (V × State) := do
  let (.object i,t) ← literal s (.boxed factory.tag factory.seed) | none
  let u ← setMethod t i Conversion.toStringKey (.always factory.toString.exit)
  let final ← setMethod u i Conversion.valueOfKey (.always factory.valueOf.exit)
  return (.object i,final)

end JsProof.Test262.JSONMethodState
