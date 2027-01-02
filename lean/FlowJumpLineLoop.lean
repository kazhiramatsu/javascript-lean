import FlowJumpRouteLoop
import FlowSeries
import Test262JumpLine

/-!
A line break terminates the restricted production. Its following
identifier is a separate expression, with a real read if control could
reach it. Both loop heads have their own index and update.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpLineComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpLine (Job Site readIndex writeIndex current agrees sample)
abbrev World := JumpLine.State
variable {s t : World} {again nl : Bool} {site : Site} {j : Job} {js ks : List Job}
    {x : Block World V} {a : JumpLine.Action} {p : JumpLine.Program}

def unreachable : Block World V :=
  .read fun s => .write {s with reads := s.reads+1} (.done (.thrown (.object 0)))

def jump (again : Bool) (site : Site) (nl : Bool) : Block World V :=
  if nl then follow (.done (JumpLine.transfer again none)) unreachable
  else .done (JumpLine.transfer again (some site.outer))

theorem jump_eq (again site nl) : Implements (jump again site nl) (JumpLine.jump again site nl) := by
  intro s
  cases nl with
  | false => rfl
  | true => cases again <;> rfl

def loop (inner : Bool) (body : Block World V) (ls : List String) : Actions World V where
  test := .read fun s => fetch (readIndex inner s) fun n => .done (decide (n < 2))
  body := JumpRoute.adapt ls body
  update := .read fun s => fetch (readIndex inner s) fun n =>
    .write (writeIndex inner (n+1) s) (.done ())

theorem model (h : Implements x a) (inner ls) :
    Models (loop inner x ls) (JumpLine.forLoop inner a ls) := by
  refine ⟨?_,JumpRoute.adapt_eq h ls,?_⟩
  · intro s
    dsimp only [loop,JumpLine.forLoop]
    rw [effect,Flow.Linear.lookup]
    cases readIndex inner s <;> rfl
  · intro s
    dsimp only [loop,JumpLine.forLoop]
    rw [store,effect,Flow.Linear.lookup]
    cases readIndex inner s <;> rfl

def counted (inner : Bool) (x : Block World V) : JumpRoute.Item World V :=
  fun ls => .read fun s =>
    .write (writeIndex inner 1 s) (pump (loop inner x ls) 2 true .undef)

theorem counted_eq (h : Implements x a) (inner ls) :
    Implements (counted inner x ls) (JumpLine.counted inner a ls) :=
  fun s => pump_eq (model h inner ls) 2 true .undef (writeIndex inner 1 s)

def deadWhile : Block World V :=
  JumpRoute.constant false (.done (.normal none)) 1 true .undef []

theorem dead_eq : Implements deadWhile JumpLine.deadWhile :=
  JumpRoute.constant_eq (x := (.done (.normal none) : Block World V)) (a := TryFlow.empty) (fun _ => rfl) false 1 true .undef []

end JsProof.Test262.JumpLineComposition
