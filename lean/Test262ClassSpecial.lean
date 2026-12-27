import Test262ClassSpecialInstall

/-!
Assertion replay starts on the projected class heap with no ordinary
or generator code for the async method. The helper is required exactly
for scripts containing verifyProperty. Its write, restore and delete
effects are part of the checked trajectory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSpecial
open Values Objects
open Classes

def Program.run (p : Program) : Option (List Grammar.Observation × World) := do
  let h ← p.definition.run
  Grammar.runChecks h p.assertions

def Program.accept (helpers : Bool) (p : Program) :=
  p.base.valid helpers && p.run.isSome

def Program.both := Program.accept false
def Program.helpers := Program.accept true

def Passed (helpers : Bool) (p : Program) :=
  p.base.valid helpers = true ∧ p.definition.decl.valid = true ∧
    ∃ h trace t projected,
      p.definition.run = some h ∧ Shape p.definition.site h ∧
      Grammar.Evaluated Classes.empty p.definition.decl projected ∧ forget projected = h ∧
      Grammar.runChecks h p.assertions = some (trace,t) ∧
      Grammar.Checked h p.assertions trace t

variable {p : Program} {helpers : Bool}

theorem accept_iff : p.accept helpers = true ↔ Passed helpers p := by
  rw [Program.accept,Bool.and_eq_true]
  constructor
  · rintro ⟨valid,ok⟩
    cases ran : p.run with
    | none => rw [ran] at ok;cases ok
    | some pair =>
      obtain ⟨trace,t⟩ := pair
      obtain ⟨h,made,seen⟩ := Grammar.splitBind ran
      obtain ⟨_,done,forgot⟩ := evaluated made
      exact ⟨valid,valid_declaration _,h,trace,t,_,made,shape made,done,forgot,seen,
        Grammar.checked seen⟩
  · rintro ⟨valid,_,_,_,_,_,built,_,_,_,seen,_⟩
    refine ⟨valid,?_⟩
    rw [Program.run,built]
    change (Grammar.runChecks _ _).isSome = true
    rw [seen];rfl

theorem Passed.helper (ok : Passed helpers p) : p.base.usesHelper = helpers := by
  have valid := ok.1
  rw [Grammar.Program.valid,Bool.and_eq_true,Bool.and_eq_true] at valid
  exact of_decide_eq_true (by
    cases helpers <;> cases flag : p.base.usesHelper <;>
      rw [flag] at valid <;> first | rfl | cases valid.1.2)

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,accept_iff.mp checked⟩
end JsProof.Test262.ClassSpecial
