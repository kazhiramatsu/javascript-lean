import JModelImmutableDataViewGate

/-!
Read the getter, authenticate the offset conversion against the heap,
validate the prepared address, and decode the zero-filled bytes.
The frozen read supplies the input heap for the control read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableDataViewRead
open Test262 Test262.TypedImmutableDataView Objects
open Objects.DataViews (Format Slot Access Conversions Operation Slots)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open ImmutableMachine (action ask query)
variable {f : Format} {i : ObjectId} {k : Key} {s t u : Memory}
  {site : Site} {v w : Objects.Value}

def Read (s : Memory) (i : ObjectId) (k : Key) (v : Objects.Value) : Prop :=
  ∀ call : Calls ObjectId,
    Ends (.action (fun h => Objects.get call h i k (.object i) 2) "read DataView field")
      s (.normal v) s

theorem read_iff : Read s i k v ↔ Reads s i k v :=
  forall_congr' fun _ => action.trans get_iff.symm

def Sample (site : Site) (f : Format) (s t : Memory) (v : Objects.Value) :=
  Read s site.view (methodKey f false) (.object getFn) ∧
  Ends (.action offset "byteOffset.valueOf") s (.normal .posZero) t ∧
  Ends (ImmutableDataViewGate.check (slots site.reference) (fun _ => locked site.reference)
    site.receiver ⟨false,f⟩ (input site.reference t t)) s (.ok (access site f)) t ∧
  Ends (ask fun bytes => DataViews.readZero bytes (access site f)) data v data

theorem sample_iff : Sample site f s t v ↔ Reading site f s t v := by
  constructor
  · rintro ⟨getter,index,gate,bytes⟩
    exact ⟨read_iff.mp getter,offset_iff.mp (action.mp index),
      ImmutableDataViewGate.exact_iff.mp gate,(query.mp bytes).1⟩
  · intro r
    exact ⟨read_iff.mpr r.getter,action.mpr (offset_iff.mpr r.index),
      ImmutableDataViewGate.exact_iff.mpr r.located,query.mpr ⟨r.bytes,rfl⟩⟩

theorem comparable (left : Sample .frozen f s t v) (right : Sample .control f t u w) :
    v = w ∧ w = DataViews.zeroValue f :=
  ⟨TypedImmutableDataView.same (sample_iff.mp left) (sample_iff.mp right),
    (reading_iff.mp (sample_iff.mp right)).2.2⟩

def Receipts (f : Format) :=
  let h := afterBoth f
  h.extra = 7 ∧ h.node h.extra = some twice ∧
  Read h h.extra Assign.lengthKey (.primitive (.number (.ofNat 2))) ∧
  Read h h.extra (Assign.indexKey 0) (label offsetLabel) ∧
  Read h h.extra (Assign.indexKey 1) (label offsetLabel)

theorem receipts_iff : Receipts f ↔ Seen f :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr read_iff (and_congr read_iff read_iff)))

end JsProof.JSCert.Registered.ImmutableDataViewRead
