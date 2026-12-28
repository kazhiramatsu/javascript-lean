import Test262RegExpNameReplaceCall

/-! Isolate observations from the replacement call. The expected
strings never enter execution. Preserve the entire resulting world
for each later statement, including new arrays and groups. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameReplace
open Objects
open Values (Text)
open StringScripts (World)

structure Row where
  input : Input
  expected : Text
  deriving Lean.ToExpr

abbrev Program := List Row

def execute : Program → World → Option World
  | [],h => some h
  | row :: rows,h => do
    let (actual,t) ← replace row.input h
    if actual = row.expected then execute rows t else none

inductive Executed : Program → World → World → Prop where
  | nil : Executed [] h h
  | cons : Replaced row.input h row.expected t → Executed rows t v →
      Executed (row :: rows) h v

theorem executed (ok : execute rows h = some t) : Executed rows h t := by
  induction rows generalizing h with
  | nil => cases ok;exact .nil
  | cons row rows ih =>
    rw [execute] at ok
    obtain ⟨⟨actual,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next yes => subst actual;exact .cons (replaced ran) (ih rest)
    next => cases rest

theorem continue_after (ok : execute front h = some u) :
    execute (front ++ tail) h = execute tail u := by
  induction front generalizing h with
  | nil => cases ok;rfl
  | cons row rows ih =>
    rw [execute] at ok
    obtain ⟨⟨actual,t⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    rw [List.cons_append,execute,ran]
    dsimp only [Bind.bind,Option.bind] at rest ⊢
    split at rest
    next good => rw [ite_eq_left good];exact ih rest
    next => cases rest

def check (rows : Program) := (execute rows initial).isSome
def Verified (rows : Program) := ∃ t, Executed rows initial t

theorem verified (ok : check rows = true) : Verified rows := by
  unfold check at ok
  cases h : execute rows initial with
  | none => rw [h] at ok;cases ok
  | some t => exact ⟨t,executed h⟩

end JsProof.Test262.RegExpNameReplace
