import Test262TypedImmutableIndex
import Test262TypedArrayWriteDefine

/-!
TC39 Immutable ArrayBuffers proposal §10.4.5.3. A valid, immutable
integer-indexed property delegates to ValidateAndApplyPropertyDescriptor
with extensible=false. Every allowed update of this frozen element
leaves the descriptor identical. The caller converts the fields first.
The rejection of an invalid index still precedes the lock test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedImmutableIndex
open Objects
open TypedArrays.Immutable (Protection)
open TypedArrayIndex (Classified Valid)
open TypedArrayWrite (State Layout Primitive position)
open Objects.Properties (Fields validate)
open Values (Number)

variable {S : Type}

def defineAt (locked : Protection) (hook : Primitive S) (c : Layout) (s : State S)
    (n : Number) (d : Fields) : Option (TypedArrayWrite.Outcome S Bool) :=
  match position (c.record s) n with
  | none => some (.normal false,s)
  | some _ =>
    if locked c.view.buffer then
      let current := descriptor locked (c.snapshot s) n
      some (.normal (validate false current d).isSome,s)
    else TypedArrayWrite.defineAt hook c s n d

def define (locked : Protection) (hook : Primitive S) (c : Layout) (s : State S)
    (key : Key) (d : Fields) : Option (TypedArrayWrite.Outcome S Bool) := do
  let .numeric n ← TypedArrayIndex.route key | none
  defineAt locked hook c s n d

variable {locked : Protection} {c : Layout} {s : State S}
  {n : Number} {i : Nat} {key : Key} {d : Fields}

theorem unlocked (no : locked c.view.buffer = false) (hook : Primitive S)
    (s : State S) (key : Key) (d : Fields) :
    define locked hook c s key d = TypedArrayWrite.defineIndexed hook c s key d := by
  rw [define,TypedArrayWrite.defineIndexed]
  cases TypedArrayIndex.route key with
  | none => rfl
  | some tag =>
    cases tag with
    | ordinary => rfl
    | numeric n =>
      change defineAt _ _ _ _ n _ = TypedArrayWrite.defineAt _ _ _ _ _
      rw [defineAt,no]
      cases place : position (c.record s) n with
      | some => rfl
      | none => rw [TypedArrayWrite.defineAt,place]

theorem bad_index (tag : Classified key (.numeric n))
    (miss : ∀ i, ¬Valid (c.record s) n i) (locked : Protection)
    (hook : Primitive S) (d : Fields) :
    define locked hook c s key d = some (.normal false,s) := by
  rw [define,tag.run]
  change defineAt _ _ _ _ _ _ = _
  rw [defineAt,TypedArrayWrite.invalid_iff.mpr miss]

def frozen (x : Objects.Value) := Descriptor.data x false true false

theorem accepted_iff :
    validate false (some (frozen x)) d = some next ↔
    d.valid = true ∧ d.merge (frozen x) = frozen x ∧ next = frozen x := by
  rw [Properties.validate_iff]
  constructor
  · rintro ⟨ok,allowed,rfl⟩
    have same := Properties.frozen_data allowed
    exact ⟨ok,same,same⟩
  · rintro ⟨ok,same,rfl⟩
    refine ⟨ok,?_,same⟩
    rw [same]
    exact .inr ⟨⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩

theorem locked_definition (tag : Classified key (.numeric n))
    (hit : Valid (c.record s) n i) (yes : locked c.view.buffer = true)
    (hook : Primitive S) (d : Fields) :
    define locked hook c s key d =
      some (.normal (validate false (some (frozen ((c.snapshot s).value i))) d).isSome,s) := by
  rw [define,tag.run]
  change defineAt _ _ _ _ _ _ = _
  rw [defineAt,TypedArrayWrite.position_iff.mpr hit]
  dsimp only
  rw [ite_eq_left yes,present (a:=c.snapshot s) yes hit]
  rfl

end JsProof.Test262.TypedImmutableIndex
