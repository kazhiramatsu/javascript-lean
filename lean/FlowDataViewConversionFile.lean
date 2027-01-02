import FlowDataViewConversionRows

/-!
An allocated DataView, its optional byte alias and one authenticated helper
column. The final memory is the actual canonical store. Existing readback
and NaN payload guarantees transport to every callback.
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


structure File (p : DataViewConversion.Program) (t : Table) (s : Site) (final : Bytes) : Prop where
  helper : ByteConversions.Valid t
  prepare : Prepared p s
  callbacks : Loop (step p s t) t.values zeros final

theorem file_iff : File p t s final ↔ Verified p t s final := by
  constructor
  · intro a
    exact ⟨a.helper,prepared_iff.mp a.prepare,(rows_iff a.prepare a.helper).mp a.callbacks⟩
  · intro a
    have ok := prepared_iff.mpr a.ready
    exact ⟨a.helper,ok,drive ok a.helper a.walk⟩

theorem check_iff (valid : ByteConversions.Valid t) :
    check p = true ↔ ∃ site last, File p t site last :=
  (verified_iff valid).trans (exists_congr fun _ => exists_congr fun _ => file_iff.symm)

theorem unique {s' : Site} (a : File p t s final) (b : File p t s' next) :
    s = s' ∧ final = next :=
  (file_iff.mp a).unique (file_iff.mp b)

def Pass (helper : String) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t s final, ByteConversions.Parsed helper t ∧
    LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ File p t s final

theorem pass_iff {helper effective : String} {strict : Bool} :
    Pass helper strict effective ↔ DataViewConversion.Pass helper strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass_cut {helper src header body a b : String} {ts : Lex.Tokens}
    {program : DataViewConversion.Program}
    (harness : ∃ t, ByteConversions.Parsed helper t ∧ ByteConversions.Valid t)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass helper strict (script strict src) := by
  obtain ⟨t,source,valid⟩ := harness
  obtain ⟨s,last,run⟩ := (check_iff valid).mp ok
  exact ⟨a,b,ts,program,t,s,last,source,lexedWith _ bind comment tokens strict,parsed,run⟩

end JsProof.Test262.DataViewConversionComposition
