import ObjectDateCanonical
import ObjectStringConversion

/-!
The result of ToPrimitive selects either the date string grammar or
ToNumber. The numeric branch admits Symbol and BigInt TypeErrors.
A string outside the supported canonical grammar remains unsupported.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates.Argument
open Values (Number Text)

def clip : Completion Number → Completion Epoch
  | .normal n => .normal (TimeClip.run n)
  | .typeError => .typeError
  | .throwValue v => .throwValue v

def noCodec : Strings.Codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩

def primitive : Value → Option (Completion Epoch)
  | .primitive (.text s) => (Canonical.parse s).map Completion.normal
  | v => (noCodec.asNumber v).map clip

def Interpreted : Value → Completion Epoch → Prop
  | .primitive (.text s),out =>
      ∃ e, Canonical.Parsed s e ∧ TimeClip.Clips (Canonical.number e) e ∧ out = .normal e
  | v,out => ∀ codec : Strings.Codec, (codec.asNumber v).map clip = some out

theorem text_iff {s : Text} {out : Completion Epoch} :
    primitive (.primitive (.text s)) = some out ↔ Interpreted (.primitive (.text s)) out := by
  constructor
  · intro ok
    rw [primitive] at ok
    cases answer : Canonical.parse s with
    | none => rw [answer] at ok; cases ok
    | some e =>
      rw [answer] at ok; cases ok
      have source := Canonical.parsed answer
      exact ⟨e,source,source.clipped,rfl⟩
  · rintro ⟨e,source,_,rfl⟩
    rw [primitive,source.exec]; rfl

theorem numeric_iff {x : Value} {out : Completion Epoch}
    (other : ∀ s, x ≠ .primitive (.text s)) :
    primitive x = some out ↔ ∀ codec : Strings.Codec, (codec.asNumber x).map clip = some out := by
  constructor
  · intro ok codec
    cases x with
    | symbol | object => exact ok
    | primitive d =>
      cases d with
      | text s => exact False.elim (other s rfl)
      | flag b => cases b <;> exact ok
      | _ => exact ok
  · intro all
    have fixed := all noCodec
    cases x with
    | symbol | object => exact fixed
    | primitive d =>
      cases d with
      | text s => exact False.elim (other s rfl)
      | _ => exact fixed

theorem primitive_iff {x : Value} {out : Completion Epoch} :
    primitive x = some out ↔ Interpreted x out := by
  cases x with
  | symbol | object => exact numeric_iff (by intro s eq; cases eq)
  | primitive d =>
    cases d with
    | text => exact text_iff
    | _ => exact numeric_iff (by intro s eq; cases eq)

theorem valid {x e} (ok : Interpreted x (.normal e)) : e.Valid := by
  have ran := primitive_iff.mpr ok
  cases x with
  | object | symbol => cases ran
  | primitive d =>
    cases d with
    | text s =>
      obtain ⟨_,source,_,eq⟩ := ok
      cases eq; exact source.valid
    | flag b => cases b <;> cases ran <;> exact TimeClip.valid _
    | big => cases ran
    | number | null | undef => cases ran; exact TimeClip.valid _

theorem symbol (i : SymbolId) : Interpreted (.symbol i) .typeError :=
  primitive_iff.mp rfl
theorem bigint (n : Int) : Interpreted (.primitive (.big n)) .typeError :=
  primitive_iff.mp rfl
theorem undefined_argument : Interpreted .undef (.normal .invalid) := primitive_iff.mp rfl

end JsProof.Objects.Dates.Argument
