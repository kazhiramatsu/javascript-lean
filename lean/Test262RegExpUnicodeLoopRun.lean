import Test262RegExpUnicodeLoopFor

/-! Repeated var loops reinitialize both indices and strings before
every read. Other mutable local bindings are not in scope. The
String.fromCharCode name and intrinsic use the static String projection.
The constructor and errors use the extended RegExp heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeLoop
open StringScripts (World)
open RegExpUnicodeError (Extends Step step checkOne preserved start)

inductive Stmt where
  | direct (x : Objects.RegExpFault.Input)
  | loop (body : Body)
  deriving Lean.ToExpr, Repr

abbrev Program := List Stmt

def testRow : Stmt → Bool
  | .direct x => checkOne x
  | .loop b => b.check

def check (xs : Program) := xs.all testRow

inductive Ran : World → Program → World → Prop where
  | nil : Ran h [] h
  | direct : Step h x → Ran (RegExpUnicodeError.next h).2 xs u → Ran h (.direct x :: xs) u
  | loop : Iterates b h b.low t → Ran t xs u → Ran h (.loop b :: xs) u

theorem ran (known : Extends h) (ok : check xs = true) : ∃ u, Ran h xs u ∧ Extends u := by
  unfold check at ok
  induction xs generalizing h with
  | nil => exact ⟨h,.nil,known⟩
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases x with
    | direct =>
      obtain ⟨u,tail,last⟩ := ih (preserved known) rest
      exact ⟨u,.direct (step known one) tail,last⟩
    | loop b =>
      obtain ⟨t,body,more⟩ := looped (b := b) known one
      obtain ⟨u,tail,last⟩ := ih more rest
      exact ⟨u,.loop body tail,last⟩

def Verified (xs : Program) :=
  RegExpEscape.Installed ∧ ∃ u, Ran RegExpInvalid.initial xs u ∧ Extends u

theorem verified (ok : check xs = true) : Verified xs :=
  ⟨RegExpEscape.installed,ran start ok⟩

end JsProof.Test262.RegExpUnicodeLoop
