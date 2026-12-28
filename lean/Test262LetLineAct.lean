import Test262LetLineRule
import Test262GeneratorMetaEval
import Test262AssignmentVariableFault

/-!
The first statement tests false. A following assignment outside its scope is an ordinary unresolvable sloppy write. The unselected let IdentifierReference would throw if evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LetLine
open GeneratorMeta (V num key truth flag unpack repack)
open ObjectBox (World State)
open AssignmentVariable (binding initial global)
open TryFlow (empty condition withLabel)

abbrev Action := TryFlow.Action World V
abbrev Outcome := TryFlow.Outcome World V

def statement (e : Objects.Compound.Property.Expression State) : Action := fun s => do
  let (r,t) ← e s
  match r with
  | .normal v => pure (.normal (some v),t)
  | .throwValue v => pure (.thrown v,t)
  | .typeError => none

def getLet := statement (AssignmentVariable.read false "let")
def labelled := withLabel "L" (fun _ => getLet) []
def assign (v : V) := binding false "x" (CompoundAccess.constant v)
def put (v : V) := statement (Objects.Assignment.run (assign v))

theorem assignment_iff {v x s t} :
    put v s = some (.normal (some x),t) ↔
    Objects.Assignment.Executes (assign v) s (.normal x,t) := by
  rw [← Objects.Assignment.run_iff]
  constructor
  · intro h
    obtain ⟨⟨r,t⟩,ran,eq⟩ := unpack h
    cases r <;> cases eq
    exact ran
  · intro h
    unfold put statement
    rw [h]
    rfl

theorem discarded_read (fresh : AssignmentVariable.absent "let" = true) :
    getLet initial = some (.thrown (CompoundEnv.referenceError initial).1,
      (CompoundEnv.referenceError initial).2) ∧ labelled initial = getLet initial := by
  have hit : getLet initial = some (.thrown (CompoundEnv.referenceError initial).1,
      (CompoundEnv.referenceError initial).2) := by
    unfold getLet statement
    rw [AssignmentVariable.missing_read fresh]
    rfl
  refine ⟨hit,?_⟩
  rw [hit]
  exact TryFlow.labelled_iff.mpr ⟨_,hit,.thrown⟩

def follow (a b : Action) : Action := fun s => do
  let (r,t) ← a s
  match r with
  | .normal none => b t
  | .normal (some v) => pure (TryFlow.restore v (← b t))
  | other => pure (other,t)

def guardFalse (item : Action) := condition .undef truth (fun h => some (.ok (flag false),h)) item empty

theorem skipped (item : Action) (h : World) :
    guardFalse item h = some (.normal (some .undef),h) :=
  TryFlow.no_else (x := flag false) rfl rfl

theorem outside {a b : Action} {s out} :
    follow (guardFalse a) b s = some out ↔ ∃ t, b s = some t ∧ TryFlow.restore .undef t = out := by
  unfold follow
  rw [skipped]
  change (do pure (TryFlow.restore .undef (← b s))) = some out ↔ _
  constructor
  · intro h
    obtain ⟨_,ran,eq⟩ := unpack h
    exact ⟨_,ran,Option.some.inj eq⟩
  · rintro ⟨_,ran,rfl⟩
    exact repack ran rfl

inductive Rest where
  | empty
  | write (n : Nat)
  deriving Lean.ToExpr

def Rest.act : Rest → Action
  | .empty => TryFlow.empty
  | .write n => put (num n)

structure Program where
  enclosed : Bool
  rest : Rest
  deriving Lean.ToExpr

def Program.act (p : Program) : Action :=
  if p.enclosed then guardFalse (follow labelled p.rest.act)
  else follow (guardFalse getLet) p.rest.act

theorem inside (part : Rest) (h : World) :
    Program.act ⟨true,part⟩ h = some (.normal (some .undef),h) :=
  skipped _ _

theorem outside_write {n v h t} :
    Program.act ⟨false,.write n⟩ h = some (.normal (some v),t) ↔
    Objects.Assignment.Executes (assign (num n)) h (.normal v,t) := by
  change follow (guardFalse getLet) (put (num n)) h = _ ↔ _
  rw [outside,← assignment_iff]
  constructor
  · rintro ⟨⟨r,u⟩,ran,eq⟩
    obtain ⟨⟨res,k⟩,first,last⟩ := unpack ran
    cases res <;> cases last <;> cases eq
    exact repack first rfl
  · intro hit
    exact ⟨_,hit,rfl⟩

end JsProof.Test262.LetLine
