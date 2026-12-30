import ObjectWebCallHead

/-! The f() example writes the first flag, returning a fresh object
with an uncalled valueOf method. The other LHS is an ordinary function
named async. No branch of either function throws. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.AnnexCallTarget
open Objects.WebCallTarget

inductive Callee where
  | object
  | asyncName
  deriving Lean.ToExpr

structure Flags where
  called : Bool := false
  converted : Bool := false
  right : Bool := false
  deriving DecidableEq

inductive Return where
  | withMethod | undef

def invoke : Callee → Left Flags Return
  | .object => fun s => (.withMethod,{s with called := true})
  | .asyncName => fun s => (.undef,s)

/-- A callable conversion hook, or invoking g(), would be visible. -/
def valueOf (s : Flags) : Nat × Flags := (1,{s with converted := true})
def rhs (s : Flags) : Nat × Flags := (1,{s with right := true})

structure Action where
  op : Operator
  expectsReference : Bool
  deriving Lean.ToExpr

def attempt (fn : Callee) (a : Action) (s : Flags) : Option Flags :=
  match evaluate (classify true false a.op) (invoke fn) (fun _ t => .normal t) s with
  | .referenceError t => if a.expectsReference then some t else none
  | _ => none

structure Caught (fn : Callee) (a : Action) (s t : Flags) : Prop where
  expected : a.expectsReference = true
  enters : Enters a.op
  target : classify true false a.op = .web
  call : ∀ next, Runs (invoke fn) next s (classify true false a.op) (.referenceError t)
  after : t = (invoke fn s).2

theorem caught {fn a s t} : attempt fn a s = some t ↔ Caught fn a s t := by
  constructor
  · intro ok
    have admissible : a.op ≠ .andAssign := by
      intro bad
      rw [attempt,bad,logical_invalid] at ok
      cases ok
    rw [attempt,web admissible] at ok
    change (if a.expectsReference then some (invoke fn s).2 else none) = some t at ok
    split at ok
    next right =>
      cases ok
      exact ⟨right,enters _,web admissible,skips admissible _ _,rfl⟩
    next => cases ok
  · intro ok
    rw [attempt,evaluation_iff.mpr (ok.call _),ok.expected]
    rfl

theorem first_only {a t} (ok : Caught .object a {} t) :
    t.called = true ∧ t.converted = false ∧ t.right = false ∧
    (valueOf t).2 ≠ t ∧ (rhs t).2 ≠ t := by
  rw [ok.after]
  exact ⟨rfl,rfl,rfl,by decide,by decide⟩

theorem plain_name {a s t} (ok : Caught .asyncName a s t) : t = s :=
  ok.after

end JsProof.Test262.AnnexCallTarget
