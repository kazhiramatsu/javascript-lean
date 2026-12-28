import Test262ClassicForProgress
import ObjectAssignBox
import Test262ForOfSyntax

/-!
Construct primitive wrappers using the shared fresh allocation rule.
For this closed fragment the initial prototype records are represented
by their identities and links. No user code or lookup on them occurs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicFor
open ForOf (Exit Fault Scalar)
open JsProof.Objects.Properties (truthy)
open JsProof.Values (Datum Text Number)
open JsProof.Objects (Object Heap)
open GeneratorMeta (ascii)

/-- The literal and the primitive wrappers are distinct allocations.
The object-literal field and the wrappers' private value are recorded
even though ToBoolean does not inspect either one. -/
inductive Input where
  | literal (value : Bool)
  | primitive (d : Datum)
  | wrapped (d : Datum)
  deriving Lean.ToExpr

abbrev Store := Heap (Option Objects.Value)

def prototypes : Store :=
  ⟨[{}, {prototype := some 0}, {prototype := some 0}, {prototype := some 0}],none⟩

def proto : Objects.Value → Option Nat
  | .primitive (.flag _) => some 1
  | .primitive (.number _) => some 2
  | .primitive (.text _) => some 3
  | _ => none

def point (value : Bool) : Object :=
  {prototype := some 0,
   properties := [(.string (ascii "value"),.fresh (.primitive (.flag value)))]}

def remember (_ : Option Objects.Value) (_ : Nat) (v : Objects.Value) := some v

def box (v : Objects.Value) := Objects.Assign.freshBox proto remember prototypes v

def create : Input → Option (Objects.Value × Store)
  | .primitive d => some (.primitive d,prototypes)
  | .literal b =>
    let (i,h) := prototypes.allocate (point b)
    some (.object i,h)
  | .wrapped d => do
    let some _ := proto (.primitive d) | none
    let (.normal i,h) ← box (.primitive d) | none
    pure (.object i,h)

def Input.condition : Input → Bool
  | .primitive d => d.truth
  | _ => true

inductive Created : Input → Objects.Value → Store → Prop
  | primitive : Created (.primitive d) (.primitive d) prototypes
  | literal : prototypes.allocate (point b) = (i,h) → Created (.literal b) (.object i) h
  | wrapped : proto (.primitive d) = some j → box (.primitive d) = some (.normal i,h) →
      Created (.wrapped d) (.object i) h

theorem create_iff {x v h} : create x = some (v,h) ↔ Created x v h := by
  constructor
  · intro eq
    cases x with
    | primitive d =>
      cases eq
      exact .primitive
    | literal b =>
      rw [create] at eq
      cases made : prototypes.allocate (point b) with
      | mk i heap =>
        rw [made] at eq
        cases eq
        exact .literal made
    | wrapped d =>
      rw [create] at eq
      cases tag : proto (.primitive d) with
      | none => rw [tag] at eq; cases eq
      | some j =>
        rw [tag] at eq
        cases made : box (.primitive d) with
        | none => rw [made] at eq; cases eq
        | some out =>
          rw [made] at eq
          obtain ⟨endBox,heap⟩ := out
          cases endBox with
          | normal i =>
            cases eq
            exact .wrapped tag made
          | typeError | throwValue => cases eq
  · intro c
    cases c with
    | primitive => rfl
    | literal made => rw [create,made]
    | wrapped tag made => rw [create,tag,made]; rfl

theorem Created.truth {x v h} (a : Created x v h) : truthy v = x.condition := by
  cases a <;> rfl

theorem Created.privateSlot {d v h} (a : Created (.wrapped d) v h) :
    truthy v = true ∧ h.extra = some (.primitive d) ∧
    ∃ i obj, v = .object i ∧ prototypes.node i = none ∧ h.node i = some obj ∧
      Objects.Assign.wrapper proto (.primitive d) = some obj := by
  cases a with
  | wrapped _ made =>
    obtain ⟨_,_,wrapper,same,fresh,stored,slot,_⟩ := Objects.Assign.freshBox_effect made
    cases same
    exact ⟨rfl,slot,_,_,rfl,fresh,stored,wrapper⟩

end JsProof.Test262.ClassicFor
