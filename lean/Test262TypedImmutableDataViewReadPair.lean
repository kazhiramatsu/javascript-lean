import Test262TypedImmutableDataViewEffects

/-!
Ordinary Get through the shared prototype and two GetViewValue operations on distinct zero-filled buffers. Reading explicitly links the conversion endpoints to the prior and next heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableDataView
open JsProof.Values JsProof.Objects
open JsProof.Objects.DataViews (Operation Slot Slots Format Access Conversions Prepares)


def one (big : Bool) : Objects.Value :=
  if big then .primitive (.big 1) else .primitive (.number (.ofNat 1))

/-- The continuation endpoints are constrained by Actual for the index
and, when reached, Returned and the selected numeric conversion. -/
def input (reference : Bool) (postIndex postValue : Memory) : Conversions Memory where
  index := fun _ => (DataViews.toIndex .posZero,postIndex)
  value := fun big _ => (.ok (one big),postValue)
  little := false
  observe := fun _ => measure reference

def access (site : Site) (f : Format) : Access := ⟨⟨false,f⟩,site.buffer,0,false,none⟩

theorem slot_at (site : Site) : DataViews.read (slots site.reference) site.receiver =
    some (site.view,site.slot) := by cases site <;> rfl

structure Reading (site : Site) (f : Format) (h t : Memory) (v : Objects.Value) : Prop where
  getter : Reads h site.view (methodKey f false) (.object getFn)
  index : Actual h t
  located : Gate.Enters (slots site.reference) (fun _ => locked site.reference)
    site.receiver ⟨false,f⟩ (input site.reference t t) h (.ok (access site f),t)
  bytes : DataViews.readZero data (access site f) = some v

theorem ready (site : Site) (f : Format) (h t : Memory) :
    Gate.enter (slots site.reference) (fun _ => locked site.reference)
      site.receiver ⟨false,f⟩ (input site.reference t t) h = (.ok (access site f),t) := by
  rw [Gate.reader rfl]
  have done : Prepares (slots site.reference) site.receiver ⟨false,f⟩
      (input site.reference t t) h (.ok (access site f),t) :=
    .ready (i:=0) (t:=t) (x:=none) (slot_at site) rfl rfl (address site f false)
  rw [DataViews.prepares_iff.mpr done]
  rfl

theorem reading_iff :
    Reading site f h t v ↔
      Reads h site.view (methodKey f false) (.object getFn) ∧
      Actual h t ∧ v = DataViews.zeroValue f := by
  have r : DataViews.readZero data (access site f) = some (DataViews.zeroValue f) :=
    DataViews.fresh_read (prepared.clean site) rfl
  constructor
  · intro p
    exact ⟨p.getter,p.index,Option.some.inj (p.bytes.symm.trans r)⟩
  · rintro ⟨get,side,rfl⟩
    exact ⟨get,side,Gate.enter_iff.mp (ready _ _ _ _),r⟩

theorem lhs (f : Format) :
    Reading .frozen f (realm f) (afterFirst f) (DataViews.zeroValue f) := by
  refine reading_iff.mpr ⟨?_,offset_first f,rfl⟩
  intro c
  apply get_iff.mpr
  cases f <;> rfl

theorem rhs (f : Format) :
    Reading .control f (afterFirst f) (afterBoth f) (DataViews.zeroValue f) := by
  refine reading_iff.mpr ⟨?_,offset_second f,rfl⟩
  intro c
  apply get_iff.mpr
  cases f <;> rfl

theorem same {f : Format} (left : Reading .frozen f h t v)
    (right : Reading .control f t u w) : v = w :=
  (reading_iff.mp left).2.2.trans (reading_iff.mp right).2.2.symm

end JsProof.Test262.TypedImmutableDataView
