import Test262ClassEvalParse
import Test262ClassEvalField

/-!
The driver checks both the normal and abrupt observations required by
the source. A passing throw assertion exhibits a contextual violation in
the independently decoded eval Script and a flag left untouched. The
strict variant is unavailable when the outer Script binds arguments.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.FieldEval
open Values Objects

def agrees (observed : Bool) : Option Bool → Bool
  | none => true
  | some expected => observed == expected

theorem agrees_iff (observed : Bool) (expected : Option Bool) :
    agrees observed expected = true ↔ ∀ b, expected = some b → observed = b := by
  cases expected with
  | none => exact iff_of_true rfl (by intro _ h; cases h)
  | some b =>
    rw [agrees,beq_iff_eq]
    exact ⟨by intro h _ eq; cases eq; exact h,fun h => h _ rfl⟩

def Goal.accepts (trace : Trace p) : Goal → Bool
  | .effect expected =>
    match trace.last with
    | .normal _ b => b == expected
    | _ => false
  | .syntax expected =>
    match trace.last with
    | .syntaxError .. => agrees trace.last.flag expected
    | _ => false
  | .observe before d =>
    match trace.last with
    | .normal (some v) _ => agrees trace.before before && Harness.same v d
    | _ => false

inductive Satisfied {p : Payload} (t : Trace p) : Goal → Prop
  | effect : t.last = .normal observed written → Satisfied t (.effect written)
  | syntax : t.last.rejected = some (site,reason) →
      Violation p.context p.code reason → t.last.flag = false →
      (∀ b, expected = some b → t.last.flag = b) → Satisfied t (.syntax expected)
  | observe : t.last = .normal (some d) flag →
      (∀ b, expected = some b → t.before = b) → Satisfied t (.observe expected d)

theorem satisfied {p : Payload} {t : Trace p} {goal} (ok : Goal.accepts t goal = true) :
    Satisfied t goal := by
  cases goal with
  | effect expected =>
    rw [Goal.accepts] at ok
    cases state : t.last with
    | normal result b =>
      rw [state] at ok
      have eq : b = expected := beq_iff_eq.mp ok
      cases eq
      exact .effect state
    | _ => rw [state] at ok; cases ok
  | «syntax» expected =>
    rw [Goal.accepts] at ok
    cases state : t.last with
    | syntaxError site why bad =>
      rw [state] at ok
      have hit : t.last.rejected = some (site,why) := by rw [state]; rfl
      refine .syntax hit bad (Reply.rejection hit).2 ?_
      rw [state]
      exact (agrees_iff _ _).mp ok
    | _ => rw [state] at ok; cases ok
  | observe expected d =>
    rw [Goal.accepts] at ok
    cases state : t.last with
    | normal value b =>
      rw [state] at ok
      cases value with
      | none => cases ok
      | some v =>
        change (agrees t.before expected && Harness.same v d) = true at ok
        obtain ⟨first,last⟩ := Bool.and_eq_true _ _ |>.mp ok
        cases (Harness.same_iff _ _).mp last
        exact .observe state ((agrees_iff _ _).mp first)
    | _ => rw [state] at ok; cases ok

def Program.check (p : Program) (modes : Modes) : Bool :=
  (!modes.includes true || p.strictOK) &&
    match p.run with
    | some trace => p.driver.goal.accepts trace
    | none => false

def Program.success (p : Program) (strict : Bool) : Prop :=
  (strict = true → p.setup.argument = none) ∧
  ∃ trace, p.run = some trace ∧ Satisfied trace p.driver.goal

theorem Program.sound {p : Program} {required : Modes} (ok : p.check required = true)
    {strict : Bool} (included : required.includes strict = true) : p.success strict := by
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨mode,ran⟩ := ok
  constructor
  · intro yes
    rw [yes] at included
    rw [included] at mode
    change p.setup.argument.isNone = true at mode
    cases val : p.setup.argument with
    | none => rfl
    | some _ => rw [val] at mode; cases mode
  · cases trace : p.run with
    | none => rw [trace] at ran; cases ran
    | some t =>
      rw [trace] at ran
      exact ⟨t,rfl,satisfied ran⟩

theorem Program.success.syntax {p : Program} {strict expected}
    (run : p.success strict) (goal : p.driver.goal = .syntax expected) :
    ∃ trace site reason, p.run = some trace ∧ trace.last.rejected = some (site,reason) ∧
      Contains p.decl.init.code.term reason ∧ p.decl.init.context.blocks reason = true ∧
      trace.last.flag = false ∧ (∀ b, expected = some b → b = false) := by
  obtain ⟨t,ran,ok⟩ := run.2
  rw [goal] at ok
  cases ok with
  | «syntax» thrown bad untouched checked =>
    exact ⟨t,_,_,ran,thrown,bad.1,bad.2,untouched,
      fun _ h => (checked _ h).symm.trans untouched⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ Parsed ts p ∧ p.success strict

theorem pass {src header body : String} {ts : Tokens} {p : Program} {required : Modes}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check required = true) (strict : Bool) (included : required.includes strict = true) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed read,Program.sound ok included⟩
end JsProof.Test262.Classes.FieldEval
