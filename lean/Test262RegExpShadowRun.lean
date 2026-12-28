import Test262RegExpShadowObserve

/-! A script may install, observe and replace inherited groups
repeatedly. Assigning undefined at the end is an ordinary write. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShadow
open Objects
open Values (Text)
open StringScripts (World)

inductive Statement where
  | check (probe : Probe)
  | shared (p : Install)
  | restore
  | substitute (r : Request)
  deriving Lean.ToExpr

def apply (c : Context) (h : World) : Statement → Option World
  | .check p => if checkProbe h c.result p then some h else none
  | .shared p => install .shared h p
  | .restore => clear h
  | .substitute r => replace c r h

inductive Step (c : Context) (h : World) : Statement → World → Prop where
  | check : Observed h c.result p → Step c h (.check p) h
  | shared : Installed .shared h p t → Step c h (.shared p) t
  | restore : Cleared h t → Step c h .restore t
  | substitute : Replaced c r h t → Step c h (.substitute r) t

theorem step (ok : apply c h a = some t) : Step c h a t := by
  cases a with
  | check =>
    rw [apply] at ok
    split at ok
    next yes => cases ok;exact .check (observed yes)
    next => cases ok
  | shared => exact .shared (installed ok)
  | restore => exact .restore (cleared ok)
  | substitute => exact .substitute (replaced ok)

def execute (c : Context) : List Statement → World → Option World
  | [],h => some h
  | a :: rest,h => (apply c h a).bind (execute c rest)

inductive Executed (c : Context) : List Statement → World → World → Prop where
  | nil : Executed c [] h h
  | cons : Step c h a u → Executed c rest u t → Executed c (a :: rest) h t

theorem executed (ok : execute c as h = some t) : Executed c as h t := by
  induction as generalizing h with
  | nil => cases ok;exact .nil
  | cons a tail ih =>
    rw [execute] at ok
    obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (step first) (ih rest)

structure Program where
  input : Source
  subject : Text
  body : List Statement
  deriving Lean.ToExpr

def check (p : Program) :=
  match start p.subject p.input with
  | none => false
  | some (c,h) => (execute c p.body h).isSome

def Verified (p : Program) :=
  ∃ c h t, Started p.subject p.input c h ∧ Executed c p.body h t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next c h hit =>
    cases done : execute c p.body h with
    | none => rw [done] at ok;cases ok
    | some t => exact ⟨c,h,t,started hit,executed done⟩

end JsProof.Test262.RegExpShadow
