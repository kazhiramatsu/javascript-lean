import Test262RegExpWordProjection

/-! Arbitrarily many primitive substitutions. The same literal,
subject and validators belong to the body of the helper and are
reused for every call. Each call has a freshly allocated matcher. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpWordFallback
open Objects
open Values (Text)
open Strings.RegExpIteration (Match)
open RegExpWord (Argument Binding Replaced Reloaded Projects Compared)

structure Body where
  subject : Text
  global : Bool
  tests : List Match
  deriving Lean.ToExpr

structure Program where
  body : Body
  first : Argument
  rest : List Argument
  deriving Lean.ToExpr

def Body.pass (p : Body) := Strings.allowed p.subject &&
  Strings.WordPattern.validate p.global p.subject (.ready 0) p.tests

def check (p : Program) := p.body.pass

def Used (p : Body) (b : Binding) (a : Argument) (d : Binding) :=
  Projects b b.realm.heap ∧ Replaced b a d ∧ Reloaded d p.subject p.global ∧
    ∃ h, Compared d.handler p.global p.subject (.ready 0) (d.start p.global).2 p.tests h ∧
      Projects d h

theorem used {p : Body} (ok : p.pass = true) (b : Binding) (a : Argument) :
    Used p b a (b.argument a) := by
  rw [Body.pass,Bool.and_eq_true,Strings.allowed_iff] at ok
  have changed := RegExpWord.replaced b a
  have made := RegExpWord.reloaded changed.fallback ok.1 p.global
  have test := (Strings.WordPattern.validate_iff ok.1.2
    (Strings.WordPattern.initial p.global p.subject)).mp ok.2
  obtain ⟨h,run,kept⟩ := RegExpWord.compare made.ready ok.1.2
    (Strings.WordPattern.initial _ _) test
  exact ⟨RegExpWord.reentry _,changed,made,h,run,RegExpWord.projected made run kept⟩

inductive Runs (p : Body) : Binding → List Argument → Binding → Prop where
  | done : Runs p b [] b
  | cons : Used p b a d → Runs p d rest final → Runs p b (a :: rest) final

theorem runs {p : Body} (ok : p.pass = true) (b : Binding) (xs : List Argument) :
    ∃ final, Runs p b xs final := by
  induction xs generalizing b with
  | nil => exact ⟨b,.done⟩
  | cons a rest ih =>
    obtain ⟨final,tail⟩ := ih (b.argument a)
    exact ⟨final,.cons (used ok b a) tail⟩

def Verified (p : Program) :=
  (∃ final, Runs p.body {} (p.first :: p.rest) final) ∧
    (∀ b a, Used p.body b a (b.argument a))

theorem verified (ok : check p = true) : Verified p :=
  ⟨runs ok _ _,used ok⟩

end JsProof.Test262.RegExpWordFallback
