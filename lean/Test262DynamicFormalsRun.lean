import Test262DynamicFormalsBody

/-! Host authorization precedes parsing of parameters and body. The
caller strictness is retained in the interface so that independence
can be stated explicitly. There is no invocation of generated code. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicFormals
open Objects.DynamicFunction
open Values (Text)
open DynamicFunction (Host Form)

inductive Claim where
  | normal (binding : Option String)
  | syntaxError
  deriving Repr, Lean.ToExpr

structure Program where
  mode : Form
  strings : List Text
  claim : Claim
  deriving Repr, Lean.ToExpr

def literal : Action Unit Empty Text Text := fun _ x => some (.ok x,())

theorem strings (xs : List Text) : Ordered literal () xs (.ok xs,()) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih => exact .next (v := x) rfl ih

theorem prepared (xs : List Text) : Prepared literal literal () xs (.ok (separate xs),()) :=
  .normal (strings xs) (strings xs)

def withScope : Statement → Bool
  | .withScope => true
  | _ => false

def invalid (p : Parsed) :=
  Formals.rejects p.strict p.formals (withScope p.body)

def Early (p : Parsed) :=
  p.strict = true ∧ (Formals.Conflict p.formals ∨ p.body = .withScope)

theorem early_iff (p : Parsed) : invalid p = true ↔ Early p := by
  rw [invalid,Formals.rejects_iff,Early]
  have test : withScope p.body = true ↔ p.body = .withScope := by
    cases p.body <;> simp only [withScope,reduceCtorEq,Bool.false_eq_true]
  exact and_congr Iff.rfl (or_congr Iff.rfl test)

-- Only the formal count and the resulting function's standard own
-- properties are observed. The complete parsed body stays in Parsed.
def metadata (p : Parsed) : DynamicFunction.Code := ⟨p.formals,.implicit⟩

def Installed (mode : Form) (p : Parsed) : Prop :=
  DynamicFunction.target mode = FunctionGate.functionId ∧
  (DynamicFunction.install (metadata p)).node DynamicFunction.dynamicId =
    some (DynamicFunction.dynamicNode (metadata p)) ∧
  (DynamicFunction.dynamicNode (metadata p)).own Objects.Assign.lengthKey =
    some (DynamicFunction.lengthDesc p.formals.length)

theorem installed (form : Form) (p : Parsed) : Installed form p :=
  ⟨DynamicFunction.ordinary_target form,DynamicFunction.installed _,DynamicFunction.own_length _⟩

inductive Outcome where
  | denied | syntaxError (p : Parsed) | created (p : Parsed)

def construct (host : Host) (_caller : Bool) (form : Form) (src : Source) : Option Outcome := do
  if !host src then return .denied
  let p ← readSource src
  if invalid p then return .syntaxError p
  let _ ← FunctionInstance.resolves DynamicFunction.base (DynamicFunction.target form)
    DescriptorScripts.prototypeKey FunctionGate.proto
  return .created p

theorem independent (host : Host) (one two : Bool) (form : Form) (src : Source) :
    construct host one form src = construct host two form src := rfl

theorem denied {host : Host} {src : Source} (no : host src = false) (caller : Bool) (form : Form) :
    construct host caller form src = some .denied := by
  rw [construct,no]; rfl

theorem conflict {src : Source} {p : Parsed} (read : readSource src = some p)
    (bad : Early p) (caller : Bool) (form : Form) :
    construct DynamicFunction.allow caller form src = some (.syntaxError p) := by
  rw [construct,read]
  change (if invalid p then some (Outcome.syntaxError p) else _) = _
  rw [ite_eq_left ((early_iff p).mpr bad)]

theorem success {src : Source} {p : Parsed} (read : readSource src = some p)
    (good : ¬ Early p) (caller : Bool) (form : Form) :
    construct DynamicFunction.allow caller form src = some (.created p) := by
  rw [construct,read]
  have clean : ¬ invalid p = true := fun bad => good ((early_iff p).mp bad)
  change (if invalid p then some (Outcome.syntaxError p) else _) = _
  rw [ite_eq_right clean,DynamicFunction.ordinary_target]
  rfl

def check (program : Program) : Bool :=
  match readSource (separate program.strings),program.claim with
  | some p,.syntaxError => invalid p
  | some p,.normal _ => !invalid p
  | _,_ => false

def Verified (program : Program) : Prop :=
  let src := separate program.strings
  Prepared literal literal () program.strings (.ok src,()) ∧
  ∃ p, Decodes src p ∧
    match program.claim with
    | .syntaxError => Early p ∧ ∀ caller,
        construct DynamicFunction.allow caller program.mode src = some (.syntaxError p)
    | .normal _ => ¬ Early p ∧ Installed program.mode p ∧ ∀ caller,
        construct DynamicFunction.allow caller program.mode src = some (.created p)

theorem verified {program : Program} (ok : check program = true) : Verified program := by
  unfold check at ok
  refine ⟨prepared _,?_⟩
  cases read : readSource (separate program.strings) with
  | none => rw [read] at ok; cases program.claim <;> cases ok
  | some p =>
    refine ⟨p,decoded read,?_⟩
    rw [read] at ok
    cases claim : program.claim with
    | syntaxError =>
      rw [claim] at ok
      have invalid := (early_iff p).mp ok
      exact ⟨invalid,fun caller => conflict read invalid caller _⟩
    | normal =>
      rw [claim] at ok
      have clean : ¬ Early p := by
        intro bad
        change (!invalid p) = true at ok
        rw [(early_iff p).mpr bad] at ok
        cases ok
      exact ⟨clean,installed _ _,fun caller => success read clean caller _⟩

end JsProof.Test262.DynamicFormals
