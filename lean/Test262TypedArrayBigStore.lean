import Test262TypedArrayBigValue

/-! Decode each stored word with the actual signed or unsigned codec.
The image records what a later read will observe, including truncation.
The simulation preserves every byte of all other backing blocks. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBigConversion
open Objects TypedArrays
open Values (Number Datum)
open TypedArrayWrite (Layout State Mutation)
open TypedArrayUpdate (Image Mirrors)

def store (k : Element) (a : Image) (n : Number) (z : Int) : Option Image :=
  match a.index n with
  | none => some a
  | some i => do
    let f := TypedArrayResize.format k
    let (word,_) ← f.encode (TypedArrayIndex.converted k (.big z))
    let .primitive result := f.decode word | none
    return a.update i result

variable {S : Type} {a b : Image} {c : Layout} {s t : State S} {n : Number} {z : Int}

theorem changed (original : Mirrors a c s) (valid : TypedArrayIndex.Valid (c.record s) n i)
    (mutation : Mutation c s n (.big z) t)
    (code : ByteConversions.Encoded (TypedArrayResize.format c.view.element)
      (TypedArrayIndex.converted c.view.element (.big z)) d) :
    Mirrors (a.update i d) c t := by
  refine ⟨original.family,original.agrees,?_,?_⟩
  · rw [mutation.record]; exact original.size
  intro count size j short
  change (if i = j then Objects.Value.primitive d else a.cell j) = _
  by_cases same : i = j
  · subst j;rw [ite_eq_left rfl]
    exact ((mutation.readback valid).mpr code).symm
  · rw [ite_eq_right same,mutation.other valid same]
    exact original.cells count size j short

theorem stored (original : Mirrors a c s) (run : store c.view.element a n z = some b) :
    ∃ t, Mutation c s n (.big z) t ∧ Mirrors b c t := by
  rw [store] at run
  cases located : a.index n with
  | none =>
    rw [located] at run; cases run
    exact ⟨s,.invalid (original.missing located),original⟩
  | some i =>
    rw [located] at run
    obtain ⟨⟨word,nan⟩,encoded,rest⟩ := Assign.bind_some_iff.mp run
    have valid := original.valid.mp located
    have effect : Mutation c s n (.big z) (TypedArrayWrite.write c s i word) := .hit valid encoded
    cases decoded : (TypedArrayResize.format c.view.element).decode word with
    | object | symbol => dsimp only at rest;rw [decoded] at rest;cases rest
    | primitive d =>
      dsimp only at rest
      rw [decoded] at rest;cases rest
      exact ⟨_,effect,changed original valid effect ⟨word,nan,encoded,decoded⟩⟩

theorem dispatched (big : TypedArrayWrite.isBig c.view.element = true)
    (mutation : Mutation c s n (.big z) t) (hook : TypedArrayWrite.Primitive S) :
    TypedArrayWrite.ElementWrite hook c s n (.primitive (.big z)) (.normal true,t) := by
  refine .done (.scalar rfl ?_) mutation
  rw [TypedArrayWrite.scalar,big];rfl

end JsProof.Test262.TypedArrayBigConversion
