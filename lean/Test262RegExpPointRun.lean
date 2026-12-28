import Test262RegExpAttempt
import Test262RegExpPointPattern

/-! Every assertion allocates its own new receiver. Array allocation
and strict lastIndex effects of successful calls persist in the
heap used to evaluate the next literal. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPoint
open Objects
open Values (Text)
open RegExpAttempt (assertTest Tested tested)
open RegExpCursor (Context initial create allocated)
open StringScripts (World)

structure Case where
  source : RegExpSyntax.Literal
  subject : Text
  expected : Bool
  deriving Lean.ToExpr

abbrev Program := List Case

def step (x : Case) (h : World) :=
  let (c,t) := create x.source h
  assertTest true c t x.subject x.expected

def execute : Program → World → Option World
  | [],h => some h
  | x :: xs,h => do execute xs (← step x h)

structure Entered (x : Case) (h t : World) : Prop where
  fresh : h.node (create x.source h).1.id = none
  allocated : (create x.source h).2.node (create x.source h).1.id = some StringFlags.literal
  pattern : (create x.source h).1.code = x.source.code
  observed : Tested true (create x.source h).1 (create x.source h).2 x.subject x.expected t

theorem entered (ok : step x h = some t) : Entered x h t :=
  let fresh := allocated x.source h
  ⟨fresh.1,fresh.2.1,fresh.2.2,tested ok⟩

inductive Ran : Program → World → World → Prop where
  | empty : Ran [] h h
  | next : Entered x h t → Ran xs t u → Ran (x :: xs) h u

theorem ran (ok : execute xs h = some t) : Ran xs h t := by
  induction xs generalizing h with
  | nil => cases ok;exact .empty
  | cons x xs ih =>
    obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (entered hit) (ih rest)

theorem continue_after (ok : execute xs h = some t) (tail : Program) :
    execute (xs ++ tail) h = execute tail t := by
  induction xs generalizing h with
  | nil => cases ok;rfl
  | cons x xs ih =>
    obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
    rw [List.cons_append,execute,hit]
    exact ih rest

def check (xs : Program) := (execute xs initial).isSome
def Verified (xs : Program) := ∃ t, Ran xs initial t

theorem verified (ok : check xs = true) : Verified xs := by
  cases hit : execute xs initial with
  | none => rw [check,hit] at ok;cases ok
  | some t => exact ⟨t,ran hit⟩

end JsProof.Test262.RegExpPoint
