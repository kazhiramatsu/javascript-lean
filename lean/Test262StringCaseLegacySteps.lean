import Test262StringCaseLegacyRun

/-! A positive Script must reach a comparison. Each successful guard
skips its throw block. Normal updates carry into the next statement. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCaseLegacy
open Objects.Strings.Casing (Direction)
open StringScripts (World)
open StringCalls (Input Target remember origin)

inductive Statement where
  | bind (name : String) (input : Input)
  | transfer (dest : Target) (d : Direction)
  | verify (test : Guard)
  deriving Lean.ToExpr

abbrev Program := List Statement

def step (h : World) : Statement → Option World
  | .bind name x => do
    let (v,t) ← x.eval h
    return remember name v t
  | .transfer dest d => StringMethodLoan.transfer (site d) h dest
  | .verify g => observe h g

inductive Step (h : World) : Statement → World → Prop where
  | bind : Input.eval x h = some (v,t) → Step h (.bind name x) (remember name v t)
  | transfer : StringMethodLoan.Transferred (site d) h dest t → Step h (.transfer dest d) t
  | verify : Skipped h g t → Step h (.verify g) t

theorem step_sound (ok : step h stmt = some t) : Step h stmt t := by
  cases stmt with
  | bind =>
    obtain ⟨⟨v,u⟩,hit,done⟩ := Objects.Assign.bind_some_iff.mp ok
    cases done
    exact .bind hit
  | transfer => exact .transfer (StringMethodLoan.transferred ok)
  | verify => exact .verify (skipped ok)

def run (h : World) : Program → Option World
  | [] => some h
  | x :: xs => (step h x).bind (fun t => run t xs)

inductive Runs : World → Program → World → Prop where
  | nil : Runs h [] h
  | cons : Step h x t → Runs t xs final → Runs h (x :: xs) final

theorem runs (ok : run h p = some t) : Runs h p t := by
  induction p generalizing h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨u,hit,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .cons (step_sound hit) (ih rest)

def observes (p : Program) := p.any fun x => match x with | .verify _ => true | _ => false
def check (p : Program) := observes p && (run initial p).isSome
def Verified (p : Program) :=
  (∀ d, StringGuard.Listed (StringCase.method d) ∧
    StringMethodLoan.Resolved (site d) initial (.object origin) initial) ∧
    observes p = true ∧ ∃ final, Runs initial p final

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨yes,done⟩ := (Bool.and_eq_true _ _).mp ok
  refine ⟨installed,yes,?_⟩
  cases hit : run initial p with
  | none => rw [hit] at done;cases done
  | some final => exact ⟨final,runs hit⟩

end JsProof.Test262.StringCaseLegacy
