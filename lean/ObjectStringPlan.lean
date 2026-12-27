import ObjectStringConversion

/-! Conversion traces for string built-ins. The continuation receives
the returned value and the next heap. A failed request has no suffix,
including when the callback changed the heap before throwing. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings
open Values (Text Datum Number)

inductive Request : Type → Type where
  | text (v : Value) : Request Text
  | number (v : Value) : Request Number
  | regexp (v : Value) : Request Bool

inductive Event where
  | text (v : Value) (result : Completion Text)
  | number (v : Value) (result : Completion Number)
  | regexp (v : Value) (result : Completion Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

variable {S A : Type}

def Request.invoke (ops : Ops S) (h : Heap S) : Request A → Option (Outcome S A)
  | .text v => toText ops h v
  | .number v => toNumber ops h v
  | .regexp v => ops.isRegExp h v

def Request.record : Request A → Completion A → Event
  | .text v,c => .text v c
  | .number v,c => .number v c
  | .regexp v,c => .regexp v c

def Request.Evaluated (ops : Ops S) (h : Heap S) : Request A → Outcome S A → Prop
  | .text v,out => Coerced ops h v .string ops.codec.asText out
  | .number v,out => Coerced ops h v .number ops.codec.asNumber out
  | .regexp v,out => ops.isRegExp h v = some out

theorem evaluated_iff {ops : Ops S} {h : Heap S} {r : Request A} {out : Outcome S A} :
    r.invoke ops h = some out ↔ r.Evaluated ops h out := by
  cases r
  · exact coerce_iff
  · exact coerce_iff
  · exact Iff.rfl

structure Trace (S : Type) where
  result : Completion Datum
  heap : Heap S
  events : List Event

def Trace.prepend (ev : Event) (out : Trace S) : Trace S :=
  {out with events := ev :: out.events}

inductive Plan where
  | done (answer : Datum)
  | typeError
  | ask {A : Type} (r : Request A) (k : A → Plan)

def Plan.run (ops : Ops S) (h : Heap S) : Plan → Option (Trace S)
  | .done v => some ⟨.normal v,h,[]⟩
  | .typeError => some ⟨.typeError,h,[]⟩
  | .ask r k =>
    match r.invoke ops h with
    | none => none
    | some (.typeError,t) => some ⟨.typeError,t,[r.record .typeError]⟩
    | some (.throwValue e,t) => some ⟨.throwValue e,t,[r.record (.throwValue e)]⟩
    | some (.normal a,t) => ((k a).run ops t).map (Trace.prepend (r.record (.normal a)))

inductive Executes (ops : Ops S) : Heap S → Plan → Trace S → Prop where
  | done : Executes ops h (.done v) ⟨.normal v,h,[]⟩
  | typeError : Executes ops h .typeError ⟨.typeError,h,[]⟩
  | failed {A : Type} {r : Request A} {k : A → Plan} :
    r.Evaluated ops h (.typeError,t) → Executes ops h (.ask r k) ⟨.typeError,t,[r.record .typeError]⟩
  | thrown {A : Type} {r : Request A} {k : A → Plan} :
    r.Evaluated ops h (.throwValue e,t) →
    Executes ops h (.ask r k) ⟨.throwValue e,t,[r.record (.throwValue e)]⟩
  | next {A : Type} {a : A} {r : Request A} {k : A → Plan} :
    r.Evaluated ops h (.normal a,t) → Executes ops t (k a) out →
    Executes ops h (.ask r k) (out.prepend (r.record (.normal a)))

section
variable {ops : Ops S} {h : Heap S} {p : Plan} {out other : Trace S}

theorem Executes.run (proof : Executes ops h p out) : p.run ops h = some out := by
  induction proof with
  | done | typeError => rfl
  | failed step | thrown step => rw [Plan.run,evaluated_iff.mpr step]
  | next step _ ih => simp only [Plan.run,evaluated_iff.mpr step,ih,Option.map_some]

theorem run_iff : p.run ops h = some out ↔ Executes ops h p out := by
  refine ⟨?_,Executes.run⟩
  induction p generalizing h out with
  | done => intro ok;cases ok;exact .done
  | typeError => intro ok;cases ok;exact .typeError
  | ask req k ih =>
    rw [Plan.run]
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

theorem deterministic (a : Executes ops h p out) (b : Executes ops h p other) : out = other :=
  Option.some.inj (a.run.symm.trans b.run)

end

inductive Effects (ops : Ops S) : Heap S → List Event → Completion Datum → Heap S → Prop where
  | done : Effects ops h [] c h
  | failed {A : Type} {r : Request A} : r.Evaluated ops h (.typeError,t) →
      Effects ops h [r.record .typeError] .typeError t
  | thrown {A : Type} {r : Request A} : r.Evaluated ops h (.throwValue e,t) →
      Effects ops h [r.record (.throwValue e)] (.throwValue e) t
  | next {A : Type} {a : A} {r : Request A} : r.Evaluated ops h (.normal a,t) →
      Effects ops t tail c u → Effects ops h (r.record (.normal a) :: tail) c u

theorem effects {ops : Ops S} {h : Heap S} {p : Plan} {out : Trace S} (proof : Executes ops h p out) : Effects ops h out.events out.result out.heap := by
  induction proof with
  | done | typeError => exact .done
  | failed step => exact .failed step
  | thrown step => exact .thrown step
  | next step _ ih => exact .next step ih

end JsProof.Objects.Strings
