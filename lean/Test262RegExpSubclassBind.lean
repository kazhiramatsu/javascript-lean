import Test262RegExpSubclassTable

/-! Array binding patterns use IteratorStepValue for each element.
A nested pattern finishes (including IteratorClose) before reading
the next outer binding. A fully filled pattern still closes its
iterator instead of consuming an extra next result. The admitted
array iterator prototype chain has no return method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclass
open Objects
open Objects.Iteration
open StringScripts (World getter)
open RegExpDot (layout)
open IteratorResult (doneKey valueKey)
open Indexed (read resume25 plain)

def pull (w : Scene) : Option (ObjectId × Scene) := do
  let (j,t) ← resume25 layout w
  if read t.heap j doneKey = some (.primitive (.flag false)) then
    let .object i ← read t.heap j valueKey | none
    return (i,t)
  else none

def Pulled (w : Scene) (i : ObjectId) (t : Scene) :=
  ∃ j, Indexed.Step (plain layout) w (j,t) ∧ ArrayBody.active t j (.object i)

theorem pulled (ok : pull w = some (i,t)) : Pulled w i t := by
  obtain ⟨⟨j,_⟩,ran,more⟩ := Assign.bind_some_iff.mp ok
  dsimp only at more
  split at more
  next openIt =>
    obtain ⟨_,got,done⟩ := Assign.bind_some_iff.mp more
    split at done
    next => cases done;exact ⟨j,Indexed.pure_step.mp ran,openIt,got⟩
    next => cases done
  next => cases more

def returnKey := PrimitiveHome.key "return"

def bindValues (iterator : ObjectId) : List Objects.Value → Scene → Option World
  | [],w => do
    let (.normal (.primitive .undef),t) ←
      get getter w.heap iterator returnKey (.object iterator) 4 | none
    return t
  | x :: xs,w => do
    let (j,t) ← resume25 layout w
    if ArrayBody.active t j x then bindValues iterator xs t else none

inductive Bound (iterator : ObjectId) : List Objects.Value → Scene → World → Prop where
  | closed : Get getter w.heap iterator returnKey (.object iterator) 4 (.normal .undef,t) →
      Bound iterator [] w t
  | step : Indexed.Step (plain layout) w (j,t) → ArrayBody.active t j x →
      Bound iterator xs t u → Bound iterator (x :: xs) w u

theorem bound (ok : bindValues it xs w = some u) : Bound it xs w u := by
  induction xs generalizing w with
  | nil =>
    rw [bindValues] at ok
    obtain ⟨_,got,last⟩ := Assign.bind_some_iff.mp ok
    split at last
    next => cases last;exact .closed (get_iff.mpr got)
    next => cases last
  | cons x xs ih =>
    rw [bindValues] at ok
    obtain ⟨⟨j,_⟩,ran,more⟩ := Assign.bind_some_iff.mp ok
    dsimp only at more
    split at more
    next active => exact .step (Indexed.pure_step.mp ran) active (ih more)
    next => cases more

def unpack (nested : Bool) (r : Row) (h : World) (i : ObjectId) : Option World := do
  let w ← start h i
  if nested then
    let (k,t) ← pull w
    let p ← start t.heap k
    let v ← bindValues t.heap.nodes.length r.pair p
    bindValues h.nodes.length r.tail {t with heap := v}
  else bindValues h.nodes.length r.flat w

def Unpacked (nested : Bool) (r : Row) (h : World) (i : ObjectId) (u : World) :=
  ∃ w, Started h i w ∧
    if nested then ∃ k t p v, Pulled w k t ∧ Started t.heap k p ∧
      Bound t.heap.nodes.length r.pair p v ∧ Bound h.nodes.length r.tail {t with heap := v} u
    else Bound h.nodes.length r.flat w u

theorem unpacked (ok : unpack nested r h i = some u) : Unpacked nested r h i u := by
  obtain ⟨w,got,more⟩ := Assign.bind_some_iff.mp ok
  refine ⟨w,started got,?_⟩
  split at more
  next yes =>
    rw [ite_eq_left yes]
    obtain ⟨⟨k,t⟩,entered,rest⟩ := Assign.bind_some_iff.mp more
    obtain ⟨p,began,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨v,inner,outer⟩ := Assign.bind_some_iff.mp rest
    exact ⟨k,t,p,v,pulled entered,started began,bound inner,bound outer⟩
  next no => rw [ite_eq_right no];exact bound more

end JsProof.Test262.RegExpSubclass
