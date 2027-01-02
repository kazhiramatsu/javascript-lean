import FlowTryForInWalk
import Test262TryForInOperation

/-!
A case with computed throw must reach the target property. Its data
read observes the array itself as receiver. Compare after writing
the iteration key and before any later iteration can start.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryForInComposition
open Flow.Linear
open Values (Text)
open Objects.ForIn (still Cursor)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryLoop (Store Scope)
open TryLoopComposition (Atom Statement Represents build builds)
open TryForIn (Suite)
open ConcatScripts (Realm)
variable {s t : Store} {ctx : Setup} {b : Suite} {r : TryFlow.Result Atom}
  {scope : Scope} {xs : ThrowArray.Triple}

def read (ctx : Setup) (k : Text) : Code Store Text :=
  fetch (ctx.heap.node ctx.array) fun obj =>
    fetch (obj.own (.string k)) fun
      | .data (.primitive (.text x)) .. => .done x
      | _ => .blocked "missing string data property"

theorem read_eq (ctx k s) :
    effect (read ctx k) s = (TryForIn.fetch ctx k).map fun x => (x,s) := by
  rw [read,Flow.Linear.lookup,TryForIn.fetch]
  cases ctx.heap.node ctx.array with
  | none => rfl
  | some obj =>
    dsimp only [Option.bind,Bind.bind]
    rw [Flow.Linear.lookup]
    cases obj.own (.string k) with
    | none => rfl
    | some desc =>
      cases desc with
      | accessor => rfl
      | data v =>
        cases v with
        | primitive d => cases d <;> rfl
        | _ => rfl

theorem receiver {k x : Text} (ok : Trace (read ctx k) s x t) :
    s = t ∧ Objects.Get SearchEffects.total ctx.heap ctx.array (.string k) (.object ctx.array)
      1 (.normal (ThrowArray.str x),ctx.heap) := by
  rw [Trace,trace_iff,read_eq] at ok
  cases hit : TryForIn.fetch ctx k with
  | none => rw [hit] at ok; cases ok
  | some v =>
    rw [hit] at ok
    cases ok
    exact ⟨rfl,TryForIn.fetch_read hit⟩

def body (ctx : Setup) (suite : Suite) (scope : Scope) : Body Store Atom := fun k =>
  (TryLoopComposition.put (.x 0) (.text k)).bind fun _ =>
    match suite with
    | .statements p => build p scope
    | .trigger target msg =>
      (read ctx k).bind fun x => .read fun u =>
        .write {u with compared := u.compared+1}
          (if x = target then .done (.thrown (.text msg)) else .done (.normal (some .undef)))

theorem body_eq (ctx b scope k s) : effect (body ctx b scope k) s = Suite.run b ctx scope k s := by
  unfold body
  rw [TryLoopComposition.put,resume]
  dsimp only [store,effect,Option.map,Option.bind,Bind.bind]
  cases b with
  | statements p => exact builds p scope _
  | trigger target msg =>
    dsimp only [Suite.run]
    rw [sequence,read_eq]
    cases TryForIn.fetch ctx k with
    | none => rfl
    | some x =>
      dsimp only [Option.bind,Bind.bind,Option.map]
      rw [effect,effect]
      by_cases eq : x = target
      · rw [ite_eq_left eq,ite_eq_left eq]; rfl
      · rw [ite_eq_right eq,ite_eq_right eq]; rfl

def loop (ctx : Setup) (b : Suite) : Statement := fun scope =>
  (walk ctx.heap (body ctx b scope) 64 (Objects.ForIn.start ctx.array) .undef).bind fun result =>
    insist (b.require result.2) (.done result.2)

theorem loop_eq (ready : Ready ctx) (b) : Represents (loop ctx b) (TryForIn.loop ctx b) := by
  intro scope s
  rw [loop,sequence,walk_eq (body_eq ctx b scope) ready,TryForIn.loop]
  cases TryForIn.complete (b.run ctx scope) ctx.keys .undef s with
  | none => rfl
  | some result =>
    obtain ⟨ks,out,t⟩ := result
    dsimp only [Option.map,Option.bind,Bind.bind,pack]
    rw [test];rfl

theorem loop_iff (ready : Ready ctx) (valid : ctx.Valid) :
    Trace (loop ctx b scope) s r t ↔ TryForIn.Visited ctx b scope s (r,t) := by
  rw [Trace,trace_iff,loop_eq ready b scope s,TryForIn.loop_iff valid]

end JsProof.Test262.TryForInComposition
