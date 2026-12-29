import Test262NumericWrappersCall

/-!
A source row can use strict numeric comparison, SameValue or a text
comparison. Successful rows carry the updated heap into the following
row. The right-hand call occurs after the first conversion finishes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericWrappers
open JsProof.Values JsProof.Objects
open NumericPrefix (V Op Policy Expected)
open BoxedBrand (Family World)

inductive Right where
  | literal (d : Datum)
  | call (c : Call)
  deriving Repr,DecidableEq,Lean.ToExpr

def compare (strict : Bool) : Datum → Datum → Bool
  | .number n,.number m => if strict then n.strictEqual m else n.sameValue m
  | .text s,.text t => decide (s = t)
  | _,_ => false

def Right.eval (h : World) : Right → Option (Datum × World)
  | .literal d => some (d,h)
  | .call c => do
    let (v,t) ← c.eval h
    return (.number v,t)

inductive Observed (h : World) : Right → Datum → World → Prop where
  | number : Called c h n t → Observed h (.call c) (.number n) t
  | direct : Observed h (.literal v) v h

theorem observed_iff : Right.eval h r = some (v,t) ↔ Observed h r v t := by
  constructor
  · intro ok
    cases r with
    | literal => cases ok;exact .direct
    | call c =>
      obtain ⟨⟨_,_⟩,call,result⟩ := Assign.bind_some_iff.mp ok
      cases result
      exact .number (called_iff.mp call)
  · intro ok
    cases ok with
    | direct => rfl
    | number call => exact Assign.bind_some_iff.mpr ⟨_,called_iff.mpr call,rfl⟩

structure Row where
  branch : Bool
  form : Flavor
  input : Call
  right : Right
  deriving Repr,DecidableEq,Lean.ToExpr

def pass (h : World) (q : Row) : Option World := do
  let (v,t) ← q.input.eval h
  let x ← transform q.form v
  let (y,u) ← Right.eval t q.right
  if compare q.branch x y then some u else none

def Passed (h : World) (q : Row) (u : World) : Prop :=
  ∃ v t x y, Called q.input h v t ∧ transform q.form v = some x ∧
    Observed t q.right y u ∧ compare q.branch x y = true

theorem pass_iff : pass h q = some u ↔ Passed h q u := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,left,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨x,form,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨y,w⟩,right,ok⟩ := Assign.bind_some_iff.mp more
    dsimp only at ok
    split at ok
    next good =>
      cases ok
      exact ⟨v,t,x,y,called_iff.mp left,form,observed_iff.mp right,good⟩
    next => cases ok
  · rintro ⟨v,t,x,y,left,form,right,ok⟩
    refine Assign.bind_some_iff.mpr ⟨_,called_iff.mpr left,
      Assign.bind_some_iff.mpr ⟨_,form,Assign.bind_some_iff.mpr ⟨_,observed_iff.mpr right,?_⟩⟩⟩
    exact ite_eq_left ok

def execute (h : World) : List Row → Option World
  | [] => some h
  | q::qs => (pass h q).bind fun t => execute t qs

inductive Sequence : World → List Row → World → Prop where
  | done (h) : Sequence h [] h
  | next : Passed h q t → Sequence t qs u → Sequence h (q::qs) u

theorem execute_iff : execute h qs = some u ↔ Sequence h qs u := by
  induction qs generalizing h with
  | nil =>
    constructor
    · intro eq;cases eq;exact .done _
    · intro run;cases run;rfl
  | cons q qs ih =>
    constructor
    · intro eq
      obtain ⟨_,ok,next⟩ := Assign.bind_some_iff.mp eq
      exact .next (pass_iff.mp ok) (ih.mp next)
    · intro ok
      cases ok with
      | next test sub => exact Assign.bind_some_iff.mpr ⟨_,pass_iff.mpr test,ih.mpr sub⟩

theorem Sequence.unique (one : Sequence h qs t) (two : Sequence h qs u) : t = u :=
  Option.some.inj ((execute_iff.mpr one).symm.trans (execute_iff.mpr two))

structure Program where
  rows : List Row
  deriving Repr,DecidableEq,Lean.ToExpr

def approved (a : Program) :=
  decide (a.rows ≠ []) && (execute BoxedBrand.initial a.rows).isSome

def Effects (a : Program) :=
  a.rows ≠ [] ∧ ∃ t, Sequence BoxedBrand.initial a.rows t

theorem approved_iff : approved a = true ↔ Effects a := by
  rw [approved,Effects,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr Iff.rfl
  constructor
  · intro ok
    cases eq : execute BoxedBrand.initial a.rows with
    | none => rw [eq] at ok;cases ok
    | some t => exact ⟨t,execute_iff.mp eq⟩
  · rintro ⟨_,run⟩
    rw [execute_iff.mpr run]
    rfl

end JsProof.Test262.NumericWrappers
