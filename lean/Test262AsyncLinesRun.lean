import Test262AsyncLinesASI
import Test262AsyncLinesObjects

/-!
Tight bindings create closures and cannot satisfy the throws test. Only the restricted production separated by a line break reaches the unresolved async read. The helper branch has its own checked entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncLines
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (V key flag str ascii)

inductive Program where
  | split (escaped : Bool) (tail : Tail)
  | joined (tail : Tail)
  | expression
  | declaration
  | intrinsic
  deriving Lean.ToExpr, Repr

def Program.needsHelper : Program → Bool
  | .intrinsic => true
  | _ => false

def closes : Tail → Bool
  | .arrow => (fresh "").2.role (fresh "").1 |>.callable
  | .declaration => declare.isSome

theorem tight_no_throw (branch : Tail) : closes branch = true := by cases branch <;> rfl

def joinedResult (branch : Tail) : Option (Objects.Completion V) :=
  if closes branch then some (.normal .undef) else none

theorem joined_normal (branch : Tail) : joinedResult branch = some (.normal .undef) := by
  rw [joinedResult,tight_no_throw]
  rfl

def observes (strict : Bool) : Program → Bool
  | .split _ branch => observed strict branch
  | .joined branch =>
    match joinedResult branch with
    | some (.throwValue e) => CompoundEnv.referenceMatch AssignmentVariable.initial e
    | _ => false
  | .expression => decide (property = some .undef)
  | .declaration => decide (instanceResult = some true)
  | .intrinsic => decide (arrowResult = some (.object AsyncFactory.base,.object AsyncFactory.base))

def Success (strict : Bool) : Program → Prop
  | .split _ branch => Caught strict branch
  | .joined _ => False
  | .expression => shape "foo" ∧ (fresh "foo").2.read "foo" = none ∧ property = some .undef
  | .declaration => shape "foo" ∧ ∃ h, declare = some h ∧
      h.read "foo" = some (.object (fresh "foo").1) ∧ instanceResult = some true
  | .intrinsic => shape "" ∧ (∃ h, helper = some h ∧ h.read "AsyncFunction" = some (.object AsyncFactory.ctor) ∧
      (AsyncFactory.allocate h AsyncFactory.base "" 0).1 ≠ (fresh "").1) ∧
      arrowResult = some (.object AsyncFactory.base,.object AsyncFactory.base)

theorem checked (strict : Bool) (p : Program) : observes strict p = true ↔ Success strict p := by
  cases p with
  | split _ branch => exact detected strict branch
  | joined branch =>
    rw [observes,Success,joined_normal]
    constructor <;> intro e <;> cases e
  | expression => exact ⟨fun _ => localName,fun _ => rfl⟩
  | declaration => exact ⟨fun _ => globalName,fun _ => rfl⟩
  | intrinsic => exact ⟨fun _ => arrow,fun _ => rfl⟩

def approved (useHelper : Bool) (p : Program) :=
  decide (p.needsHelper = useHelper) && (observes false p && observes true p)

def Runs (useHelper : Bool) (p : Program) :=
  p.needsHelper = useHelper ∧ ∀ strict, Success strict p

theorem approved_iff {useHelper p} :
    approved useHelper p = true ↔ Runs useHelper p := by
  rw [approved,Runs,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,checked,checked]
  constructor
  · rintro ⟨h,a,b⟩
    exact ⟨h,fun strict => by cases strict with
      | true => exact b
      | false => exact a⟩
  · exact fun h => ⟨h.1,h.2 false,h.2 true⟩

end JsProof.Test262.AsyncLines
