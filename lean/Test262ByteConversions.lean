import Test262ByteConversionBig

/-! Every column is aligned with the entire input list. No supplier
of a script assertion can affect the selected conversion format.
The BigInt64 conversions are checked separately against input values. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ByteConversions

structure Valid (t : Table) : Prop where
  length : t.values.length = 56
  aligned : ∀ f, Aligned f t.values (t.expected f)
  bigInt64 : ∀ x ∈ t.values, BigCase x

theorem Valid.counts (ok : Valid t) (f : Field) : (t.expected f).length = 56 :=
  (ok.aligned f).length.symm.trans ok.length

theorem Valid.each (ok : Valid t) (f : Field) (seen : atIndex t.values i = some x) :
    ∃ y, atIndex (t.expected f) i = some y ∧ Row f x y :=
  (ok.aligned f).each seen

theorem Valid.ofChecks {t : Table} (len : t.values.length = 56)
    (number : ∀ f, check f t.values (t.expected f) = true)
    (bigInt64 : t.values.all big = true) : Valid t :=
  ⟨len,fun f => check_iff.mp (number f),all_big.mp bigInt64⟩

end JsProof.Test262.ByteConversions
