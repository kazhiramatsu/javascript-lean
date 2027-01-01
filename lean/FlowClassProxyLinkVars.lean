import FlowClassInspectThen
import FlowClassCommandAfter
import FlowClassLinearFallback
import FlowClassLinearScope
import FlowClassPrototypeWalk
import FlowClassJournal
import Test262ProxyPrototypeOrder
import Test262ProxyPrototypeStable
import Test262ProxyPrototype

/-! Explicit variable bindings distinguish callback locals from the
    enclosing script. Declaring a constructor gives the function
    and its prototype separate fresh identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

abbrev Code := Flow.Linear.Code World
abbrev Log := List Event
abbrev Reply := Response × Log
abbrev Work := Code Reply

def add (o : Object) : Code ObjectId := emit fun s => s.fresh o
def create (o : Object) : Code V := (add o).bind fun i => .done (.object i)

def assign (decl : Bool) (x : String) (v : V) : Code Unit :=
  .read fun s =>
    fetch (if decl then bind s.vars x v else change s.vars x v) fun vars =>
    .write {s with vars} (.done ())

theorem assigned (decl x v s) :
    Flow.Linear.effect (assign decl x v) s = (put s decl x v).map receipt := by
  rw [assign,Flow.Linear.effect,put]
  cases decl with
  | true => cases eq : bind s.vars x v <;> dsimp only [World.declare,ite_true] <;> rw [eq] <;> rfl
  | false =>
    cases eq : change s.vars x v <;>
      dsimp only [World.assign,ite_false,Bool.false_eq_true] <;> rw [eq] <;> rfl

def reserve (xs : List String) : Code Unit :=
  Flow.Series.compile (fun x => assign true x .undef) xs

theorem reserved (xs s) : Flow.Linear.effect (reserve xs) s = (s.reserve xs).map receipt :=
  Flow.Linear.Commands.series (walk := World.reserve) (run := fun s x => s.declare x .undef)
    (fun x s => assigned true x .undef s) (fun _ => rfl) (fun _ _ _ => rfl) s xs

def function (x : String) : Code Unit :=
  .read fun s =>
  (add dataObject).bind fun proto =>
  (add {}).bind fun fn =>
  (assign true x (.object fn)).bind fun _ =>
  .read fun t => .write {t with actors := (fn,proto)::s.actors} (.done ())

theorem defined (x s) : Flow.Linear.effect (function x) s = (s.defineFunction x).map receipt := by
  rw [function,Flow.Linear.effect,sequence,add,Flow.Linear.emit_effect,World.defineFunction]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,add,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,assigned]
  dsimp only [put,ite_true]
  cases ((s.fresh dataObject).2.fresh {}).2.declare x
    (.object ((s.fresh dataObject).2.fresh {}).1) <;> rfl

def resolve (env : Env) (x : String) : Code V :=
  .read fun s => fetch (s.resolve env x) .done

theorem resolved (env x s) : Reads s (resolve env x) (s.resolve env x) :=
  Reads.take _

def idOf (env : Env) (x : String) : Code ObjectId :=
  (resolve env x).bind fun
    | .object i => .done i
    | _ => .blocked "object required"

theorem identity_effect (env x s) : Reads s (idOf env x) (s.idOf env x) := by
  rw [idOf,World.idOf]
  apply (resolved env x s).bind
  intro v
  cases v <;> rfl

def ordinary (i : ObjectId) : Code Object :=
  .read fun s =>
    insist ((s.link i).isNone && (find i s.handlers).isNone && (find i s.actors).isNone)
      (fetch (s.heap.node i) .done)

theorem ordinary_effect (i s) : Reads s (ordinary i) (s.ordinary i) := by
  rw [ordinary,Reads,Flow.Linear.effect,World.ordinary]
  apply Reads.insist
  exact Reads.take _

end JsProof.Test262.ProxyPrototype.LinkFlow
