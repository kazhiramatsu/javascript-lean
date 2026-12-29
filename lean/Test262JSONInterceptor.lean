import Test262JSONHookArguments

/-! Install one first-class replacer alongside the existing table of
toJSON closures. The two calling conventions are kept separate. Only
the selected function receives the holder and the two decoded arguments.
Every other function goes through the ordinary callback dispatcher. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONInterceptor
open Objects
open Values (Text)
open GeneratorMeta (V)
open JSONCallback (World Table)
open JSONMethodState (State Info)
open Objects.Assign (bind_some_iff)

abbrev Body := State → V → Text → V → Option (Outcome Info V)

def install (w : World) : ObjectId × World :=
  let id := w.heap.nodes.length
  let t := (JSONStringValue.addFunction (JSONMethodState.asPlain w.heap)).2
  (id,{w with heap := JSONMethodState.extend w.heap t})

theorem installed (w : World) :
    let (i,t) := install w
    JSONStringRealm.callable (JSONMethodState.asPlain t.heap) i = true ∧
      t.table = w.table ∧ t.heap.extra.calls = w.heap.extra.calls := by
  dsimp only [install]
  exact ⟨JSONStringValue.function (s := JSONMethodState.asPlain w.heap) rfl,rfl,rfl⟩

def dispatch (fn : ObjectId) (body : Body) (slots : Table)
    (s : State) (i : ObjectId) (recv : V) (args : List V) : Option (Outcome Info V) := do
  if i = fn then
    let (key,value) ← JSONCallback.pair args
    body (JSONMethodState.record s i recv args) recv key value
  else JSONCallback.invoke slots s i recv args

theorem arguments {fn body slots s recv args out}
    (ran : dispatch fn body slots s fn recv args = some out) :
    ∃ key value, args = [.primitive (.text key),value] ∧
      body (JSONMethodState.record s fn recv args) recv key value = some out := by
  rw [dispatch,ite_eq_left rfl] at ran
  obtain ⟨⟨key,value⟩,pair,called⟩ := bind_some_iff.mp ran
  exact ⟨key,value,JSONCallback.pair_eq pair,called⟩

theorem original {fn body slots s i recv args out} (other : i ≠ fn)
    (ran : dispatch fn body slots s i recv args = some out) :
    JSONCallback.Invoked slots s i recv args out := by
  rw [dispatch,ite_eq_right other] at ran
  exact JSONCallback.invoked ran

def ops (fn : ObjectId) (body : Body) (w : World) : JSONSetup.Ops Info :=
  {JSONCallback.ops w.table w.heap with writer :=
    { (JSONCallback.ops w.table w.heap).writer with call := dispatch fn body w.table } }

def run (fn : ObjectId) (body : Body) (w : World) (value : V) : Option JSONCallback.Reply := do
  let (response,t) ← JSONSetup.run (ops fn body w) 32 0 w.heap value (.object fn) .undef
  return (response,{w with heap := t})

def Ran (fn : ObjectId) (body : Body) (w : World) (value : V) (out : JSONCallback.Reply) :=
  ∃ response t,
    JSONSetup.Run (ops fn body w) 32 0 w.heap value (.object fn) .undef (response,t) ∧
    out = (response,{w with heap := t})

theorem ran {fn body w value out} (ok : run fn body w value = some out) :
    Ran fn body w value out := by
  unfold run at ok
  obtain ⟨⟨answer,t⟩,wrote,last⟩ := bind_some_iff.mp ok
  exact ⟨answer,t,JSONSetup.run_iff.mp wrote,(Option.some.inj last).symm⟩

end JsProof.Test262.JSONInterceptor
