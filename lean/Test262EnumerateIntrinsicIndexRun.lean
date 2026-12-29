import ObjectEnumerateFirst
import Test262Methods
import Test262EnumerateOwnFlagRead

/-! The independent standard method table supplies only direct Object
methods. Every instance of the theorem permits unrelated host methods,
symbols and nonenumerable properties, in arbitrary creation order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerateIntrinsicIndex
open Objects Values
open Objects.Enumerate (stringsOf ContainsAt)
open Assignments (ascii)

abbrev Program := List Text

def method (entry : Properties.Method) : Option Text :=
  if entry.owner = ["Object"] then some (ascii entry.key) else none

def inventory : List Text :=
  [ascii "name",ascii "length",ascii "prototype"] ++ (Properties.standard "Object").filterMap method

def Includes (keys : List Text) (o : Object) : Prop :=
  ∀ name ∈ keys, (o.own (.string name)).isSome = true

def surface : List Text → Object
  | [] => {}
  | k::ks => (surface ks).put (.string k) (.data .undef true false true)

theorem witness (keys : List Text) : Includes keys (surface keys) := by
  induction keys with
  | nil => intro _ mem; cases mem
  | cons q qs ih =>
    intro k mem
    rw [surface]
    by_cases same : k = q
    · subst k
      rw [Object.own_put]
      rfl
    · have ne : Key.string k ≠ .string q := by intro h; cases h; exact same rfl
      rw [Object.own_put_other _ ne]
      cases mem with
      | head => exact False.elim (same rfl)
      | tail _ rest => exact ih k rest

def check (names : Program) := names.all (fun k => ForIn.recorded k inventory)

theorem required {names} (ok : check names = true) : ∀ k ∈ names, k ∈ inventory := by
  induction names with
  | nil => intro _ mem; cases mem
  | cons q qs ih =>
    change (ForIn.recorded q inventory && check qs) = true at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    intro k mem
    cases mem with
    | head => exact ForIn.recorded_iff.mp a
    | tail _ rest => exact ih b k rest

def Verified (names : Program) : Prop :=
  Includes inventory (surface inventory) ∧
  ∀ (S : Type) (f : Arrays.Factory S) (call : Calls S) (box : Assign.Boxing S)
    (h : Heap S) (id : ObjectId) (o : Object),
    h.node id = some o → Includes inventory o →
    (stringsOf true o).length ≤ Arrays.maxLength →
      ∃ out j, Enumerate.Enumerates (Enumerate.ordinary f call box) h .names (.object id) out ∧
        out.result = .normal j ∧ Enumerate.Created f h (stringsOf true o) j out.heap ∧
        ∀ k ∈ names, ∃ array n, out.heap.node j = some array ∧
          n < (stringsOf true o).length ∧ ContainsAt array k n

theorem verified {names} (ok : check names = true) : Verified names := by
  refine ⟨witness _,?_⟩
  intro S f call box h id o hit shape small
  obtain ⟨out,j,ran,done,made⟩ := Enumerate.names_created hit small f call box
  exact ⟨out,j,ran,done,made,fun k mem => made.present (shape k (required ok k mem))⟩

end JsProof.Test262.EnumerateIntrinsicIndex
