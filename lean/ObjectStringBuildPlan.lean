import ObjectStringPositionLaws

/-! String-building operations need an intrinsic RangeError and a
resource boundary. Exhaustion has no execution. A RangeError is an
observed ECMAScript result. Conversion requests, their justification
and trace entries are the same as in ObjectStringPlan. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Build
open Values (Text Number)

inductive Finish where
  | value (s : Text)
  | typeError
  | rangeError
  | throwValue (e : Value)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Report (S : Type) where
  result : Finish
  heap : Heap S
  events : List Event

def Report.prepend (event : Event) (out : Report S) : Report S :=
  {out with events := event :: out.events}

inductive Recipe where
  | done (s : Text)
  | typeError
  | rangeError
  | unavailable
  | ask {A : Type} (r : Request A) (k : A → Recipe)

def Recipe.run (ops : Ops S) (h : Heap S) : Recipe → Option (Report S)
  | .done s => some ⟨.value s,h,[]⟩
  | .typeError => some ⟨.typeError,h,[]⟩
  | .rangeError => some ⟨.rangeError,h,[]⟩
  | .unavailable => none
  | .ask r k =>
    match r.invoke ops h with
    | none => none
    | some (.typeError,t) => some ⟨.typeError,t,[r.record .typeError]⟩
    | some (.throwValue e,t) => some ⟨.throwValue e,t,[r.record (.throwValue e)]⟩
    | some (.normal v,t) => ((k v).run ops t).map (Report.prepend (r.record (.normal v)))

inductive Execution (ops : Ops S) : Heap S → Recipe → Report S → Prop where
  | done : Execution ops h (.done s) ⟨.value s,h,[]⟩
  | typeError : Execution ops h .typeError ⟨.typeError,h,[]⟩
  | rangeError : Execution ops h .rangeError ⟨.rangeError,h,[]⟩
  | failed {A : Type} {r : Request A} {k : A → Recipe} :
    r.Evaluated ops h (.typeError,t) → Execution ops h (.ask r k) ⟨.typeError,t,[r.record .typeError]⟩
  | thrown {A : Type} {r : Request A} {k : A → Recipe} :
    r.Evaluated ops h (.throwValue e,t) →
    Execution ops h (.ask r k) ⟨.throwValue e,t,[r.record (.throwValue e)]⟩
  | next {A : Type} {a : A} {r : Request A} {k : A → Recipe} :
    r.Evaluated ops h (.normal a,t) → Execution ops t (k a) out →
    Execution ops h (.ask r k) (out.prepend (r.record (.normal a)))

variable {S A : Type} {ops : Ops S} {h final : Heap S} {p : Recipe}
    {out other : Report S} {r : Request A} {k : A → Recipe}

theorem Execution.run (step : Execution ops h p out) : p.run ops h = some out := by
  induction step with
  | done | typeError | rangeError => rfl
  | failed proof | thrown proof => rw [Recipe.run,evaluated_iff.mpr proof]
  | next proof _ ih => rw [Recipe.run,evaluated_iff.mpr proof];dsimp only;rw [ih];rfl

theorem run_iff : p.run ops h = some out ↔ Execution ops h p out := by
  refine ⟨?_,Execution.run⟩
  induction p generalizing h out with
  | done => intro hit;cases hit;exact .done
  | typeError => intro hit;cases hit;exact .typeError
  | rangeError => intro hit;cases hit;exact .rangeError
  | unavailable => intro hit;cases hit
  | ask req k ih =>
    rw [Recipe.run]
    cases hit : req.invoke ops h with
    | none => intro ok;cases ok
    | some result =>
      obtain ⟨c,t⟩ := result
      intro ok
      cases c with
      | typeError => cases ok;exact .failed (evaluated_iff.mp hit)
      | throwValue => cases ok;exact .thrown (evaluated_iff.mp hit)
      | normal a =>
        obtain ⟨next,rest,rfl⟩ := Assign.map_some ok
        exact .next (evaluated_iff.mp hit) (ih _ rest)

theorem deterministic (left : Execution ops h p out) (right : Execution ops h p other) :
    out = other := Option.some.inj (left.run.symm.trans right.run)

theorem no_execution : ¬ Execution ops h .unavailable out :=
  fun proof => nomatch proof

theorem step_iff {s : Text} {es : List Event} :
    (Recipe.ask r k).run ops h = some ⟨.value s,final,es⟩ ↔
    ∃ x t rest, r.invoke ops h = some (.normal x,t) ∧
      (k x).run ops t = some ⟨.value s,final,rest⟩ ∧ es = r.record (.normal x) :: rest := by
  constructor
  · rw [Recipe.run]
    cases hit : r.invoke ops h with
    | none => intro ok;cases ok
    | some pair =>
      obtain ⟨c,t⟩ := pair
      intro ok
      cases c with
      | normal x =>
        obtain ⟨⟨c,u,events⟩,next,same⟩ := Assign.map_some ok
        cases same
        exact ⟨x,t,events,rfl,next,rfl⟩
      | _ => cases ok
  · rintro ⟨x,t,rest,step,tail,rfl⟩
    rw [Recipe.run,step];dsimp only;rw [tail];rfl

end JsProof.Objects.Strings.Build
