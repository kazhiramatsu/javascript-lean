import FlowClassSeries

/-! Some evaluators carry a state projection in their answer. Chain
    these evaluators with ordinary VM binds. At every successful bind
    the next program starts at that exact projection of the answer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Framed
open Commands (receipt)
variable {A B C W : Type}

def save (state : A → W) (a : A) : A × W := (a,state a)

variable {s : W} {x : Code W A} {f : Option A} {state : A → W} {next : A → Code W B}

theorem then_map {g : A → Option C} {finish : C → B × W}
    (head : effect x s = f.map (save state))
    (step : ∀ a, effect (next a) (state a) = (g a).map finish) :
    effect (x.bind next) s = (f >>= g).map finish := by
  rw [sequence,head]
  cases f with
  | none => rfl
  | some a => exact step a

theorem then_cmd {next : A → Code W Unit} {g : A → Option W}
    (head : effect x s = f.map (save state))
    (step : ∀ a, effect (next a) (state a) = (g a).map receipt) :
    effect (x.bind next) s = (f >>= g).map receipt :=
  then_map head step

theorem then_value {t : W} {g : Option C} {finish : C → B × W} {a : A}
    (head : effect x s = some (a,t)) (step : effect (next a) t = g.map finish) :
    effect (x.bind next) s = g.map finish := by
  rw [sequence,head]
  exact step

theorem then_heap {p : Code W Unit} {r : Option W} {k : Unit → Code W B}
    {g : W → Option C} {finish : C → B × W}
    (head : effect p s = r.map receipt)
    (step : ∀ t, effect (k ()) t = (g t).map finish) :
    effect (p.bind k) s = (r >>= g).map finish := by
  rw [sequence,head]
  cases r with
  | none => rfl
  | some t => exact step t

end JsProof.Flow.Linear.Framed
