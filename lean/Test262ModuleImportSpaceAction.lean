import Test262ModuleImportSpaceLink

/-!
ECMA-262 (2025) §§6.2.5.6, 10.4.6 and 13.15.2. The namespace
object has immutable internal write behavior, independent of its caller.
Strictness belongs to the evaluated reference. An initialized export's
writable descriptor does not imply that assignment will succeed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace
open Values

open ModuleNamespace ModuleLive

-- Reflect.set receives the Boolean result of [[Set]]. A reference
-- assignment instead performs PutValue, then yields its right operand
-- when PutValue completes normally. Deletion has no right operand.
def assignment (m : String) (k : Key) (v : Datum) (b : Bool) : Observed :=
  chain (ModuleNamespace.set m k (.scalar v) b) fun _ => yes (.plain (.scalar v))

def operand (db : Modules.Table) (owner : String) (b : Bool) (s : World) : Term → Observed
  | .apply (.set true d) p key => do
    let m ← target db s owner p
    assignment m (← keyValue s owner key) d b
  | .apply (.delete true) p key => do
    let m ← target db s owner p
    access db s m (← keyValue s owner key) (.delete b)
  | t => ModuleNamespace.evaluate db s owner t

def judge (db : Modules.Table) (owner : String) (b : Bool) (s : World) : Assertion → Option Bool
  | .same equal l r => do
    let .ok left ← operand db owner b s l | none
    let .ok right ← operand db owner b s r | none
    return (← ModuleNamespace.compare left right) == equal
  | .throws e t => do
    match ← operand db owner b s t with
    | .error actual => return e == actual
    | .ok _ => return false

theorem assignment_sloppy (m k v) : assignment m k v false = yes (.plain (.scalar v)) := rfl
theorem assignment_strict (m k v) : assignment m k v true = abrupt .typeError := rfl

theorem reflect_set (db s m k d) :
    access db s m k (.set false d) = flag false := rfl

theorem deleted {db m k found} (s : World) (h : has db m k = some found) (b : Bool) :
    access db s m k (.delete b) =
      if b && found then abrupt .typeError else flag (!found) := by
  simp only [access,remove,h]
  cases b <;> cases found <;> rfl

theorem tag_value (db s m) :
    read db s m .tag = yes (.scalar Read.moduleTag) := rfl

theorem tagged_rhs {db s owner x m}
    (h : localValue s owner x = yes (.plain (.space m))) :
    ModuleNamespace.evaluate db s owner (.get x (.constant .tag)) =
      yes (.plain (.scalar Read.moduleTag)) := by
  rw [ModuleNamespace.evaluate,property]
  dsimp only [keyValue,Option.bind_some]
  rw [h]
  rfl

theorem thrown {db owner b s e t}
    (ok : judge db owner b s (.throws e t) = some true) :
    operand db owner b s t = abrupt e := by
  rw [judge] at ok
  cases got : operand db owner b s t with
  | none => rw [got] at ok; cases ok
  | some result =>
    rw [got] at ok
    cases result with
    | ok => cases ok
    | error actual =>
      change some (e == actual) = some true at ok
      have eq : e = actual := eq_of_beq (Option.some.inj ok)
      cases eq
      rfl

end JsProof.Test262.ModuleImportSpace
