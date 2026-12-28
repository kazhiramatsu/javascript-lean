import Test262RegExpArrayExpected

/-! Arbitrarily many array-returning calls on one retained literal.
Each invocation includes the selected input's own evaluation, dynamic
lastIndex conversion and assignment before the array comparison. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArray
open Objects
open StringScripts (World)
open RegExpOperand (Operand update Updated updated)
open RegExpCursor (Context invoke Invoked invoked)

structure Row where
  reassigned : Option Operand
  input : Operand
  expected : Expected
  deriving Lean.ToExpr

structure Program where
  hoisted : Option String
  source : RegExpSyntax.Literal
  rows : List Row
  deriving Lean.ToExpr

def step (c : Context) (h : World) (x : Row) : Option World := do
  let u ← update h c.id x.reassigned
  let (.normal (.object i),t) ← invoke c .exec u x.input.eval | none
  validate t i x.expected

def Checked (c : Context) (h : World) (x : Row) (w : World) :=
  ∃ u i t, Updated h c.id x.reassigned u ∧ Invoked c .exec u x.input.eval (.normal (.object i),t) ∧
    Validated t i x.expected w

theorem checked (ok : step c h x = some w) : Checked c h x w := by
  obtain ⟨u,start,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨result,t⟩,run,done⟩ := Assign.bind_some_iff.mp rest
  cases result with
  | typeError | throwValue => cases done
  | normal v =>
    cases v with
    | primitive | symbol => cases done
    | object i => exact ⟨u,i,t,updated start,invoked run,validated done⟩

def execute (c : Context) : World → List Row → Option World
  | h,[] => some h
  | h,x :: xs => do
    let t ← step c h x
    execute c t xs

inductive Executed (c : Context) : World → List Row → World → Prop where
  | nil : Executed c h [] h
  | cons : Checked c h x t → Executed c t xs w → Executed c h (x :: xs) w

theorem executed (ok : execute c h xs = some w) : Executed c h xs w := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    rw [execute] at ok
    obtain ⟨t,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (checked one) (ih rest)

def start (p : Program) := RegExpCursor.create p.source (RegExpOperand.start p.hoisted)

def check (p : Program) := (execute (start p).1 (start p).2 p.rows).isSome

def Verified (p : Program) := ∃ w, Executed (start p).1 (start p).2 p.rows w

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute (start p).1 (start p).2 p.rows with
  | none => rw [check,hit] at ok;cases ok
  | some w => exact ⟨w,executed hit⟩

end JsProof.Test262.RegExpArray
