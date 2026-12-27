import Test262ModuleNamespaceSuper
import Test262ModuleNamespaceLoop

/-!
Evaluate namespace observations and check their completion records.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleNamespace
open Values

open ModuleLive

def evaluate (db : Modules.Table) (s : World) (owner : String) : Term → Observed
  | .literal d => yes (.plain (.scalar d))
  | .localName x => localValue s owner x
  | .get x k => property db s owner x k
  | .typeOfMember x k =>
    chain (property db s owner x k) fun v => do
      let .plain value := v | none
      yes (.plain (string value.typeName))
  | .typeOfSetPrototype => yes (.plain (string "function"))
  | .apply op p key => do
    let m ← target db s owner p
    access db s m (← keyValue s owner key) op
  | .proto op base => do proto s owner (← target db s owner base) op
  | .list op base => do
    let m ← target db s owner base
    chain (keys db s.locals m op) fun xs => yes (.keys xs)
  | .object => yes .object
  | .symbol => yes .symbol
  | .lengthTest x inclusive n => do
    let .ok (.keys xs) ← localValue s owner x | none
    flag (if inclusive then decide (n ≤ xs.length) else decide (n < xs.length))
  | .tagTest x minimum => do
    let .ok (.keys xs) ← localValue s owner x | none
    match indexOfTag xs with
    | none => flag false
    | some i => flag (decide (minimum ≤ i))
  | .freeze p => do
    let m ← target db s owner p
    plain (freeze db s.locals m)
  | .frozen p negated => do
    let m ← target db s owner p
    chain (isFrozen db s.locals m) fun b => flag (if negated then !b else b)
  | .enumerate p => do
    let m ← target db s owner p
    chain (first db s.locals m) fun enters =>
      if enters then abrupt .test else yes (.plain undef)

-- Operands are read left-to-right. All admitted operations are pure
-- observations or have no effect on a namespace. A comparison of two
-- auxiliary objects is outside the fragment.
def compare : Item → Item → Option Bool
  | .plain a,.plain b => some (V.same a b)
  | .plain (.scalar _),_ | _,.plain (.scalar _) => some false
  | _,_ => none

def verdict (db : Modules.Table) (s : World) (owner : String) : Assertion → Option Bool
  | .same equal l r => do
    let .ok left ← evaluate db s owner l | none
    let .ok right ← evaluate db s owner r | none
    return (← compare left right) == equal
  | .throws e t => do
    match ← evaluate db s owner t with
    | .error actual => return e == actual
    | .ok _ => return false

def step (db : Modules.Table) (owner : String) (s : World) : Action → Option World
  | .collection x items => initializeCollection s owner x items
  | .forKeys sequence body => do
    let items ← resolveKeys s owner sequence
    iterations db s owner items body
  | .retry x start extra p e => repeatFreeze db s owner x start extra p e
  | .base x receiver setter =>
    install s owner x (.base ⟨⟨owner,x⟩,receiver,setter⟩)
  | .derived x parent key rhs => extend s owner x parent key rhs
  | .construct x expected => newExpression db owner s x expected
  | .core cmd => do
    let after ← ModuleLive.step db owner s.locals cmd
    return {s with locals := after}
  | .save _ x rhs => do
    let .ok v ← evaluate db s owner rhs | none
    store s owner x v
  | .observe check => do
    let .true ← verdict db s owner check | none
    return {s with checks := s.checks + 1}
  | .perform t => do
    let .ok _ ← evaluate db s owner t | none
    return s

def model : ModuleEffects.Model Unit Action World :=
  ⟨Unit.project,Unit.code,fun env => {locals := env},step⟩

theorem snapshot {s owner x v after} (h : store s owner x v = some after) :
    after.locals = s.locals ∧ localValue after owner x = yes v := by
  unfold store at h
  dsimp only at h
  cases slotAt : slot ⟨owner,x⟩ s.locals with
  | none => rw [slotAt] at h; cases h
  | some cell =>
    rw [slotAt] at h
    cases cell with
    | indirect => cases h
    | direct writable old =>
      cases writable <;> cases old <;> try cases h
      refine ⟨rfl,?_⟩
      simp only [localValue,savedAt,ite_true]

theorem verified {db s owner check after}
    (h : step db owner s (.observe check) = some after) :
    verdict db s owner check = some true ∧ after.locals = s.locals ∧
    after.saved = s.saved ∧ after.checks = s.checks + 1 := by
  rw [step] at h
  cases result : verdict db s owner check with
  | none => rw [result] at h; cases h
  | some b =>
    rw [result] at h
    cases b with
    | false => cases h
    | true => cases h; exact ⟨rfl,rfl,rfl,rfl⟩

theorem thrown {db s owner e t}
    (ok : verdict db s owner (.throws e t) = some true) :
    evaluate db s owner t = abrupt e := by
  rw [verdict] at ok
  cases computed : evaluate db s owner t with
  | none => rw [computed] at ok; cases ok
  | some out =>
    rw [computed] at ok
    cases out with
    | ok => cases ok
    | error actual =>
      change some (e == actual) = some true at ok
      have eq : e = actual := eq_of_beq (Option.some.inj ok)
      cases eq
      rfl

end JsProof.Test262.ModuleNamespace
