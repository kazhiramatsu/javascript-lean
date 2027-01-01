import FlowClassFramed
import FlowClassInspect

/-! Forward optional observations and conditional branches into
    commands. Every continuation starts on the current world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Gate
open Commands (receipt)
variable {W A : Type} {s : W} {x : Code W Unit}
    {f : Option W} {g : A → Option W} {next : A → Code W Unit}

theorem allow {ok : Bool} (later : ok = true → effect x s = f.map receipt) :
    effect (insist ok x) s = (do guard ok; f).map receipt := by
  cases ok with
  | false => rfl
  | true => exact later rfl

theorem given {p : Prop} [Decidable p] (later : p → effect x s = f.map receipt) :
    effect (insist (decide p) x) s = (do guard p; f).map receipt := by
  by_cases ok : p
  · rw [decide_eq_true ok,show (guard p : Option Unit) = some () by
      unfold guard; rw [ite_eq_left ok]; rfl]
    exact later ok
  · rw [decide_eq_false ok,show (guard p : Option Unit) = none by
      unfold guard; rw [ite_eq_right ok]; rfl]
    rfl

theorem found {a : Option A} (later : ∀ v, effect (next v) s = (g v).map receipt) :
    effect (fetch a next) s = (a >>= g).map receipt := by
  cases a with
  | none => rfl
  | some v => exact later v

theorem after {a : Option A} {read : Code W A}
    (head : Query.Reads s read a)
    (later : ∀ v, effect (next v) s = (g v).map receipt) :
    effect (read.bind next) s = (a >>= g).map receipt := by
  unfold Query.Reads at head
  rw [sequence,head]
  cases a with
  | none => rfl
  | some v => exact later v

theorem observed {v : A} {read : Code W A}
    (head : effect read s = some (v,s))
    (later : effect (next v) s = f.map receipt) :
    effect (read.bind next) s = f.map receipt :=
  Framed.then_value head later

end JsProof.Flow.Linear.Gate
