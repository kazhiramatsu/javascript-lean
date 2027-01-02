import JModelImmutableDataViewWrite

/-!
Read both views in order, replace the logging array, run the setter
on the locked view and identify the thrown exception by its constructor.
An independent control setter reaches both conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableDataViewFile
open Test262 Test262.TypedImmutableDataView Objects
open Objects.DataViews (Format Slot Access Conversions Operation Slots)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open ImmutableDataViewRead
open ImmutableDataViewWrite (Safe safe public_error)
variable {p : TypedImmutableDataView.Program} {f : Format}

def CaughtAt (f : Format) :=
  let s := cleared f
  let out := raised s
  (errorRealm s).node out.1 = none ∧ Read out.2 out.1 constructorKey (.object 15) ∧
  out.2.extra = s.extra ∧ TypedImmutableDataView.Empty out.2 ∧ out.2.node 7 = some twice

theorem caught_iff : CaughtAt f ↔ Caught f := by
  constructor
  · rintro ⟨fresh,id,extra,calls,old⟩
    exact ⟨fresh,read_iff.mp id,extra,calls,old⟩
  · intro h
    exact ⟨h.fresh,read_iff.mpr h.classId,h.unchanged,h.calls,h.preserved⟩

structure Evidence (p : TypedImmutableDataView.Program) : Prop where
  keys : DataViewTable.key ⟨false,p.format⟩ = p.left ∧
    DataViewTable.key ⟨false,p.format⟩ = p.right ∧ DataViewTable.key ⟨true,p.format⟩ = p.setter
  setup : Prepared
  first : Sample .frozen p.format (realm p.format) (afterFirst p.format)
    (DataViews.zeroValue p.format)
  second : Sample .control p.format (afterFirst p.format) (afterBoth p.format)
    (DataViews.zeroValue p.format)
  logged : Receipts p.format
  reset : TypedImmutableDataView.Empty (cleared p.format) ∧ (cleared p.format).extra ≠ 7 ∧
    (cleared p.format).node 7 = some twice
  setter : Read (cleared p.format) Site.frozen.view (methodKey p.format true) (.object setFn)
  refused : Safe p.format
  raised : CaughtAt p.format

theorem evidence_iff : Evidence p ↔ TypedImmutableDataView.Runs p := by
  constructor
  · intro h
    exact ⟨h.keys.1,h.keys.2.1,h.keys.2.2,h.setup,sample_iff.mp h.first,
      sample_iff.mp h.second,receipts_iff.mp h.logged,h.reset,read_iff.mp h.setter,
      public_error h.refused,caught_iff.mp h.raised⟩
  · intro h
    exact ⟨⟨h.getL,h.getR,h.setK⟩,h.setup,sample_iff.mpr h.left,sample_iff.mpr h.right,
      receipts_iff.mpr h.old,h.fresh,read_iff.mpr h.selected,safe _,caught_iff.mpr h.asserted⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    TypedImmutableDataView.Pass strict src ↔ Accepted sys s TypedImmutableDataView.lex
      TypedImmutableDataView.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,evidence_iff.mpr d⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,evidence_iff.mp d⟩⟩

theorem contrast {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool} {src : String}
    (h : Accepted sys s TypedImmutableDataView.lex TypedImmutableDataView.parse strict src Evidence) :
    ∃ ts p, LexedWith TypedImmutableDataView.lex strict src ts ∧
      TypedImmutableDataView.parse ts = some p ∧ Safe p.format ∧ CaughtAt p.format ∧
      Writable p.format := by
  obtain ⟨ts,p,l,r,e⟩ := accepted_iff.mp h
  exact ⟨ts,p,l,r,e.refused,e.raised,(ImmutableDataViewWrite.control _).1⟩

end JsProof.JSCert.Registered.ImmutableDataViewFile
