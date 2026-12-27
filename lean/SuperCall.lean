import Init

/-! SuperCall, ECMA-262 (2025) §13.3.7.1. The enclosing derived
constructor supplies its newTarget. Arguments run before IsConstructor.
Binding receives the object returned by Construct. Instance elements
run after successful binding and can fail without undoing that binding.
Only the effects explicitly represented by the supplied operations are
claimed. -/
set_option backward.match.sparseCases false

namespace JsProof.SuperCall

abbrev Reply (S E A : Type) := Except E A × S

structure Ops (S E C A V : Type) where
  lookup : S → Reply S E C
  arguments : S → Reply S E A
  constructor : C → Bool
  typeError : E
  construct : S → C → A → C → Reply S E V
  bindThis : S → V → Reply S E Unit
  elements : S → V → Reply S E Unit

inductive Stage where
  | lookup | arguments | invalid | construct | bindThis
  deriving Repr, DecidableEq

inductive Exit (E V : Type) where
  | stopped (stage : Stage) (error : E)
  | initializer (self : V) (error : E)
  | normal (self : V)
  deriving Repr, DecidableEq

variable {S E C A V : Type}

def Exit.invoked : Exit E V → Bool
  | .stopped .lookup _ | .stopped .arguments _ | .stopped .invalid _ => false
  | _ => true

-- This records only the new binding made by this SuperCall. Any previous
-- binding remains in the supplied state even if bindThis fails.
def Exit.bound : Exit E V → Option V
  | .stopped .. => none
  | .initializer v _ | .normal v => some v

abbrev Receipt (S E V : Type) := Exit E V × S

def run (ops : Ops S E C A V) (newTarget : C) (s : S) : Receipt S E V :=
  match ops.lookup s with
  | (.error e,t) => (.stopped .lookup e,t)
  | (.ok fn,t) =>
    match ops.arguments t with
    | (.error e,u) => (.stopped .arguments e,u)
    | (.ok args,u) =>
      match ops.constructor fn with
      | false => (.stopped .invalid ops.typeError,u)
      | true =>
        match ops.construct u fn args newTarget with
        | (.error e,w) => (.stopped .construct e,w)
        | (.ok v,w) =>
          match ops.bindThis w v with
          | (.error e,b) => (.stopped .bindThis e,b)
          | (.ok (),b) =>
            match ops.elements b v with
            | (.error e,final) => (.initializer v e,final)
            | (.ok (),final) => (.normal v,final)

inductive Evaluates (ops : Ops S E C A V) (newTarget : C) (s : S) : Receipt S E V → Prop where
  | lookup : ops.lookup s = (.error e,t) → Evaluates ops newTarget s (.stopped .lookup e,t)
  | arguments : ops.lookup s = (.ok fn,t) → ops.arguments t = (.error e,u) →
      Evaluates ops newTarget s (.stopped .arguments e,u)
  | invalid : ops.lookup s = (.ok fn,t) → ops.arguments t = (.ok args,u) →
      ops.constructor fn = false → Evaluates ops newTarget s (.stopped .invalid ops.typeError,u)
  | construct : ops.lookup s = (.ok fn,t) → ops.arguments t = (.ok args,u) →
      ops.constructor fn = true → ops.construct u fn args newTarget = (.error e,w) →
      Evaluates ops newTarget s (.stopped .construct e,w)
  | binding : ops.lookup s = (.ok fn,t) → ops.arguments t = (.ok args,u) →
      ops.constructor fn = true → ops.construct u fn args newTarget = (.ok v,w) →
      ops.bindThis w v = (.error e,b) → Evaluates ops newTarget s (.stopped .bindThis e,b)
  | elements : ops.lookup s = (.ok fn,t) → ops.arguments t = (.ok args,u) →
      ops.constructor fn = true → ops.construct u fn args newTarget = (.ok v,w) →
      ops.bindThis w v = (.ok (),b) → ops.elements b v = (.error e,final) →
      Evaluates ops newTarget s (.initializer v e,final)
  | normal : ops.lookup s = (.ok fn,t) → ops.arguments t = (.ok args,u) →
      ops.constructor fn = true → ops.construct u fn args newTarget = (.ok v,w) →
      ops.bindThis w v = (.ok (),b) → ops.elements b v = (.ok (),final) →
      Evaluates ops newTarget s (.normal v,final)

variable {ops : Ops S E C A V} {target : C} {s : S} {out other : Receipt S E V}

theorem Evaluates.run (steps : Evaluates ops target s out) :
    SuperCall.run ops target s = out := by
  cases steps with
  | lookup a => rw [SuperCall.run,a]
  | arguments a b => simp only [SuperCall.run,a,b]
  | invalid a b c => simp only [SuperCall.run,a,b,c]
  | construct a b c d => simp only [SuperCall.run,a,b,c,d]
  | binding a b c d e => simp only [SuperCall.run,a,b,c,d,e]
  | elements a b c d e f | normal a b c d e f => simp only [SuperCall.run,a,b,c,d,e,f]

theorem run_iff : run ops target s = out ↔ Evaluates ops target s out := by
  refine ⟨?_,Evaluates.run⟩
  intro eq
  rw [run] at eq
  split at eq
  · next a => cases eq; exact .lookup a
  · next a =>
    split at eq
    · next b => cases eq; exact .arguments a b
    · next b =>
      split at eq
      · next c => cases eq; exact .invalid a b c
      · next c =>
        split at eq
        · next d => cases eq; exact .construct a b c d
        · next d =>
          split at eq
          · next e => cases eq; exact .binding a b c d e
          · next e =>
            split at eq
            · next f => cases eq; exact .elements a b c d e f
            · next f => cases eq; exact .normal a b c d e f

theorem Evaluates.deterministic (a : Evaluates ops target s out)
    (b : Evaluates ops target s other) : out = other := a.run.symm.trans b.run

theorem arguments_first {fn target : C} {t u : S} {e : E}
    (found : ops.lookup s = (.ok fn,t)) (bad : ops.arguments t = (.error e,u)) :
    run ops target s = (.stopped .arguments e,u) ∧
    (run ops target s).1.invoked = false ∧ (run ops target s).1.bound = none := by
  have hit := (Evaluates.arguments (newTarget := target) found bad).run
  rw [hit]
  exact ⟨rfl,rfl,rfl⟩

theorem bound_after_construct {v : V} (steps : Evaluates ops target s out)
    (bound : out.1.bound = some v) :
    ∃ fn t args u w b, ops.lookup s = (.ok fn,t) ∧ ops.arguments t = (.ok args,u) ∧
      ops.constructor fn = true ∧ ops.construct u fn args target = (.ok v,w) ∧
      ops.bindThis w v = (.ok (),b) := by
  cases steps with
  | normal a c d e f _ | elements a c d e f _ =>
    cases bound
    exact ⟨_,_,_,_,_,_,a,c,d,e,f⟩
  | _ => cases bound

end JsProof.SuperCall
