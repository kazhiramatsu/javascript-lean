import FlowDataViewConversionColumn

/-!
The callback VM and the index-by-index continuation agree for every
initial byte pattern, including distinct spans with the same value. The
validated helper supplies 56 rows and all original conversion hypotheses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewConversionComposition
open Objects Objects.DataViews DataViewConversion Flow.Linear
open ByteConversions (Table Column atIndex)
open Values (Datum)
open DataViewFlow (Trace)
variable {p : DataViewConversion.Program} {s : Site} {t : Table} {xs : Column} {x y : Datum}
    {i : Nat} {mem next final : Bytes} {v : Objects.Value}


theorem chain (ok : Prepared p s) (run : Walk p s t i xs mem final) :
    Trace (visit (step p s t) i xs) mem () final := by
  induction run with
  | nil => exact .refl
  | cons _ one _ _ rest => exact head_iff.mpr ⟨_,(step_iff ok).mpr one,rest⟩

theorem drive (ok : Prepared p s) (valid : ByteConversions.Valid t)
    (run : Walk p s t 0 t.values mem final) :
    Loop (step p s t) t.values mem final :=
  execute (chain ok run) (by rw [valid.length]; decide)

theorem rows_iff (ok : Prepared p s) (valid : ByteConversions.Valid t) :
    Loop (step p s t) t.values mem final ↔ Walk p s t 0 t.values mem final := by
  constructor
  · intro run
    obtain ⟨after,steps⟩ := (prepared_iff.mp ok).all valid mem
    exact loop_unique (drive ok valid steps) run ▸ steps
  · exact drive ok valid

theorem expanded (ok : Prepared p s) (valid : ByteConversions.Valid t) :
    Loop (step p s t) t.values mem final ↔
    Trace (visit (step p s t) 0 t.values) mem () final :=
  ⟨fun r => chain ok ((rows_iff ok valid).mp r),
    fun r => execute r (by rw [valid.length]; decide)⟩

theorem outside (ok : Prepared p s) (valid : ByteConversions.Valid t)
    (run : Loop (step p s t) t.values mem final)
    {id : ObjectId} {pos : Nat} (other : Outside p s id pos) :
    final id pos = mem id pos :=
  ((rows_iff ok valid).mp run).outside other

theorem cursor (ok : Prepared p s) (valid : ByteConversions.Valid t)
    (run : Loop (step p s t) t.values mem final) {ys zs : Column}
    (split : t.values = ys ++ x :: zs) :
    ∃ a b, Trace (visit (step p s t) 0 ys) mem () a ∧
      Trace (step p s t ys.length x) a () b ∧
      Trace (visit (step p s t) (ys.length+1) zs) b () final := by
  have visits := (expanded ok valid).mp run
  rw [split] at visits
  obtain ⟨a,pre,rest⟩ := append.mp visits
  rw [Nat.zero_add] at rest
  obtain ⟨b,one,post⟩ := head_iff.mp rest
  exact ⟨a,b,pre,one,post⟩

end JsProof.Test262.DataViewConversionComposition
