import Test262AtomicCellRun

/-!
The operations first decode both lane words, including narrowing of the supplied argument. For every accepted Number arithmetic instruction the input integers and the arithmetic result all have exact binary64 representations. The byte-level write theorem covers every operation bit without dependence on the platform byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCell
open Objects.TypedArrays (Element Witness Fixed)
open Objects.DataViews (Format Span Stores Bytes octet residue residue_bound zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open TypedArrayResize (format)

def Exact (z : Int) := (Number.ofInt z).finiteUnits =
    some (decide (z < 0),z.natAbs * 2^1074)

theorem fits_exact (ok : fits f z = true) (ordinary : f.big = false) : Exact z := by
  rw [fits,ordinary] at ok
  exact Number.int_exact (of_decide_eq_true ok)

theorem Transfer.arithmetic_bytes {f : Format} (integerKind : f.floating = false)
    (ok : Transfer f before (.arithmetic subtract x) out) :
    ∃ z a b, AtomicCell.integer f x = some z ∧ f.decode before = f.box a ∧
      f.decode (residue f.width z) = f.box b ∧
      f.encode x.value = some (residue f.width z,false) ∧
      f.encode (f.box (delta subtract a b)) = some (out.word,false) ∧
      (f.big = false → Exact a ∧ Exact b ∧ Exact (delta subtract a b)) := by
  cases ok with
  | arithmetic arg op small =>
    subst_vars
    refine ⟨_,_,_,arg,decoded integerKind _,decoded integerKind _,
      integer_encoded integerKind arg,boxed_encoded integerKind small,?_⟩
    intro ordinary
    exact ⟨f.integer_read ordinary integerKind _,f.integer_read ordinary integerKind _,
      fits_exact small ordinary⟩

theorem Transfer.bit_bytes {a : Span} (ok : Transfer f before (.bit op x) out)
    (width : a.width = f.width) (h : Bytes) :
    ∃ z, integer f x = some z ∧
      ∀ i, i < a.width →
        a.write out.word h a.buffer (a.start+i) = op.apply
          (octet a.little a.width before i) (octet a.little a.width (residue a.width z) i) := by
  cases ok with
  | bit arg =>
    refine ⟨_,arg,?_⟩
    rw [← width]
    exact fun _ inside => op.stored _ _ _ _ inside

theorem Witnessed.operand (ok : Witnessed p e maker little h log)
    (member : r ∈ log.records) (selected : r.call.step = .arithmetic subtract x) :
    let f := format e
    ∃ z a b, AtomicCell.integer f x = some z ∧ f.decode r.prior = f.box a ∧
      f.decode (residue f.width z) = f.box b ∧
      f.encode x.value = some (residue f.width z,false) ∧
      f.encode (f.box (delta subtract a b)) = some (r.reply.word,false) ∧
      (f.big = false → Exact a ∧ Exact b ∧ Exact (delta subtract a b)) := by
  have applied := (ok.observed member).1.1
  rw [selected] at applied
  exact applied.arithmetic_bytes ok.integer

theorem Witnessed.unordered (ok : Witnessed p e maker little h log)
    (member : r ∈ log.records) (plain : r.call.step.atomic = false) :
    (r.event (format e) (span e little)).order = .unordered ∧
    (r.event (format e) (span e little)).noTear = !(format e).big ∧
    r.call.check.Observed ((format e).box r.reply.result) := by
  rw [Record.event,plain]
  exact ⟨rfl,rfl,(ok.observed member).2⟩

end JsProof.Test262.AtomicCell
