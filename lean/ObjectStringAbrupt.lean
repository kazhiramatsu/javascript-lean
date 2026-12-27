import ObjectStringPlan

/-! An explicit conversion-only execution ending at the first thrown
value. The terminal computation is irrelevant on these paths, even if
normal execution would need a separate side condition on its inputs. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings
open Values (Datum)

variable {S : Type}

inductive Threw (ops : Ops S) (e : Value) :
    Heap S → Plan → List Event → Heap S → Prop where
  | stop {A : Type} {r : Request A} {k : A → Plan} :
      r.Evaluated ops h (.throwValue e,t) →
      Threw ops e h (.ask r k) [r.record (.throwValue e)] t
  | next {A : Type} {a : A} {r : Request A} {k : A → Plan} :
      r.Evaluated ops h (.normal a,t) → Threw ops e t (k a) rest u →
      Threw ops e h (.ask r k) (r.record (.normal a) :: rest) u

variable {ops : Ops S} {e : Value} {h u : Heap S} {p : Plan} {events : List Event}

theorem Threw.executed (x : Threw ops e h p events u) :
    Executes ops h p ⟨.throwValue e,u,events⟩ := by
  induction x with
  | stop fail => exact .thrown fail
  | next step _ ih => exact .next step ih

theorem Executes.threw {out : Trace S} (x : Executes ops h p out)
    (fail : out.result = .throwValue e) : Threw ops e h p out.events out.heap := by
  induction x with
  | done | typeError | failed => cases fail
  | thrown stopped => cases fail;exact .stop stopped
  | next step _ ih => exact .next step (ih fail)

theorem threw_iff :
    Threw ops e h p events u ↔ p.run ops h = some ⟨.throwValue e,u,events⟩ :=
  ⟨fun x => x.executed.run,fun x => (run_iff.mp x).threw rfl⟩

def Plan.ignoreAnswer : Plan → Plan
  | .done _ | .typeError => .typeError
  | .ask r k => .ask r fun a => (k a).ignoreAnswer

theorem Threw.ignore (x : Threw ops e h p events u) :
    Threw ops e h p.ignoreAnswer events u := by
  induction x with
  | stop fail => exact .stop fail
  | next step _ ih => exact .next step ih

theorem Threw.last (x : Threw ops e h p events u) :
    ∃ (A : Type) (r : Request A) (t : Heap S) (prior : List Event), r.Evaluated ops t (.throwValue e,u) ∧
      events = prior ++ [r.record (.throwValue e)] := by
  induction x with
  | stop fail => exact ⟨_,_,_,[],fail,rfl⟩
  | next _ _ ih =>
    obtain ⟨A,r,t,prior,hit,eq⟩ := ih
    rw [eq]
    exact ⟨A,r,t,_ :: prior,hit,rfl⟩

end JsProof.Objects.Strings
