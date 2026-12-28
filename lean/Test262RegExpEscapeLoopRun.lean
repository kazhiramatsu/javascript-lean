import Test262RegExpEscapeLoopEach

/-! Reuse direct RegExp.escape statements. Every added form consumes
an initialized string binding and leaves all bindings unchanged. The
array, callback and iterator are local to one expression or loop. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeLoop
open Values (Text)
open RegExpEscape (Env)

inductive Action where
  | whole (q : Probe)
  | each (q : Probe)
  | points (t : Template)
  deriving Lean.ToExpr, Repr

inductive Stmt where
  | core (x : RegExpEscape.Stmt)
  | use (n : String) (a : Action)
  deriving Lean.ToExpr, Repr

abbrev Program := List Stmt

def Action.check (s : Text) : Action → Bool
  | .whole q => test q s
  | .each q => unitCheck q s
  | .points t => pointCheck t s

inductive Action.Passed (s : Text) : Action → Prop where
  | whole : RegExpEscape.Escaped (q.input.fill s) (q.expected.fill s) → Passed s (.whole q)
  | each : ByUnit q s → Passed s (.each q)
  | points : ByPoint t s → Passed s (.points t)

theorem action {a : Action} (ok : a.check s = true) : a.Passed s := by
  cases a with
  | whole => exact .whole (compared ok)
  | each => exact .each (units ok)
  | points => exact .points (points ok)

def step (e : Env) : Stmt → Option Env
  | .core x => RegExpEscape.step e x
  | .use n a => do
    let s ← RegExpEscape.lookup n e
    if Objects.Strings.allowed s && a.check s then some e else none

inductive Stepped (e : Env) : Stmt → Env → Prop where
  | core : RegExpEscape.Stepped e x t → Stepped e (.core x) t
  | use : RegExpEscape.lookup n e = some s → Text.Representable s → Action.Passed s a → Stepped e (.use n a) e

theorem stepped (ok : step e x = some t) : Stepped e x t := by
  cases x with
  | core => exact .core (RegExpEscape.stepped ok)
  | use n a =>
    obtain ⟨s,read,tail⟩ := Objects.Assign.bind_some_iff.mp ok
    split at tail
    next yes =>
      cases tail
      obtain ⟨valid,done⟩ := Bool.and_eq_true_iff.mp yes
      exact .use read (Objects.Strings.allowed_iff.mp valid) (action done)
    next => cases tail

def run : Env → Program → Option Env
  | e,[] => some e
  | e,x :: xs => (step e x).bind fun t => run t xs

inductive Ran : Env → Program → Env → Prop where
  | nil : Ran e [] e
  | cons : Stepped e x t → Ran t xs u → Ran e (x :: xs) u

theorem ran (ok : run e xs = some u) : Ran e xs u := by
  induction xs generalizing e with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨t,first,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih rest)

def check (p : Program) := (run [] p).isSome
def Verified (p : Program) := Intrinsics ∧ ∃ t, Ran [] p t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases result : run [] p with
  | none => rw [result] at ok;cases ok
  | some t => exact ⟨intrinsic,t,ran result⟩

end JsProof.Test262.RegExpEscapeLoop
