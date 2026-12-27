import Test262StringNormalizeRun

/-! Declarations are fresh and writes require an existing binding.
The latest entry shadows that binding without changing aliases to
earlier object values. A successful script observes a normal result. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringNormalize
open Objects
open StringScripts (Argument World evaluate)
open StringCalls (remember)

inductive Statement where
  | bind (declare : Bool) (name : String) (expr : Argument)
  | verify (a : Assertion)
  deriving Lean.ToExpr

abbrev Program := List Statement

theorem latest (h : World) (name : String) (v : Objects.Value) :
    (remember name v h).extra.read name = some v := by
  have matchesName : (name == name) = true := by
    exact decide_eq_true (Eq.refl name)
  simp only [remember,StringScripts.State.read,StringScripts.State.binding,List.find?_cons,
    matchesName]
  rfl

def step (h : World) : Statement → Option World
  | .bind declare name x => do
    if (h.extra.binding name).isNone = declare then
      let (v,t) ← evaluate x h
      return remember name v t
    else none
  | .verify g => observed h g

inductive Step (h : World) : Statement → World → Prop where
  | bind : (h.extra.binding name).isNone = declare → evaluate x h = some (v,t) →
      Step h (.bind declare name x) (remember name v t)
  | verify : Observed h g t → Step h (.verify g) t

theorem step_sound (ok : step h stmt = some t) : Step h stmt t := by
  cases stmt with
  | bind =>
    rw [step] at ok
    split at ok
    next fresh =>
      obtain ⟨⟨v,u⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .bind fresh hit
    next => cases ok
  | verify => exact .verify (observes ok)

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
    obtain ⟨u,hit,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (step_sound hit) (ih rest)

def tests (p : Program) := p.any fun x => match x with | .verify _ => true | _ => false
def check (p : Program) := tests p && (run initial p).isSome
def Verified (p : Program) :=
  StringGuard.Listed .normalize ∧ StringMethodLoan.Resolved site initial
    (.object StringCalls.origin) initial ∧ tests p = true ∧ ∃ final, Runs initial p final

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨yes,done⟩ := (Bool.and_eq_true _ _).mp ok
  refine ⟨installed.1,installed.2,yes,?_⟩
  cases hit : run initial p with
  | none => rw [hit] at done;cases done
  | some final => exact ⟨final,runs hit⟩

end JsProof.Test262.StringNormalize
