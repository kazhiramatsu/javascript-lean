import FlowClassWithRegister

/-! Reserve each binding before evaluating an initializer. The last name
    in a declaration receives the value on the post-allocation heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Gate (found)
open Flow.Linear.Query (Reads)

def makeObject (x : Code ObjectId) : Code V :=
  x.bind fun i => .done (.object i)

theorem made {p : Code ObjectId} {s u} (ok : effect p s = u) :
    effect (makeObject p) s = (do
      let (i,t) ← u
      return (Objects.Value.object i,t)) := by
  rw [makeObject,sequence,ok]
  cases u <;> rfl

def initial : Init → Code V
  | .atom a => raw [] a
  | .literal o => makeObject (literal [] o)
  | .array => makeObject <| (fresh {}).bind fun i => .read fun t =>
    .write {t with logs := (i,[])::t.logs} (.done i)
  | .arrayChild => makeObject (fresh {prototype := some arrayProto})
  | .handler h => makeObject (register h)
  | .proxy revocable a h => makeObject (wrap revocable a h)

theorem initial_effect (init s) : effect (initial init) s = s.initial init := by
  cases init with
  | atom => exact raw_effect ..
  | literal o => exact made (literal_effect [] o s)
  | array => rfl
  | arrayChild => rfl
  | handler h => exact made (register_effect h s)
  | proxy r a h => exact made (wrap_effect r a h s)

def reserve : List String → Code Unit
  | [] => .done ()
  | x::xs => .read fun s => fetch (ProxyCall.bind s.vars x .undef) fun vars =>
    .write {s with vars} (reserve xs)

theorem reserve_effect (xs s) : effect (reserve xs) s = (s.reserve xs).map receipt := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [reserve,effect,World.reserve]
    apply found
    intro vars
    exact ih _

def declare (xs : List String) (init : Option Init) : Code Unit :=
  (reserve xs).bind fun _ => match init with
  | none => .done ()
  | some v => fetch xs.getLast? fun x => (initial v).bind (assign x)

theorem declare_effect (xs init s) :
    effect (declare xs init) s = (s.declare xs init).map receipt := by
  rw [declare.eq_def,World.declare.eq_def]
  apply Flow.Linear.Framed.then_heap (reserve_effect xs s)
  intro t
  cases init with
  | none => rfl
  | some v =>
    apply found
    intro x
    apply Flow.Linear.Gate.value (initial_effect v t)
    intro v u
    exact assign_effect ..

end JsProof.Test262.ProxyWith.ScopeFlow
