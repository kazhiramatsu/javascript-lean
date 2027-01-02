import JModelIntlGetterBinding
import JModelDataSlotProbe
import FlowBuiltinProbeAccessor

/-!
Descriptor checks read the missing setter before removing the accessor.
Metadata checks read the function's requested field and preserve all
outcomes of the registered data-property helper in the same heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.GetterMetadata
open Test262 Test262.IntlGetter Objects
open GeneratorMeta (key str V)
open Flow (Runs)
open IntrinsicOwn (HasSlot Part Fresh Reads)
open IntrinsicPlans (equal system Trace)
open IntrinsicType (Callability typeOf)
variable {S : Type} {h t u : Heap S} {global : Object} {calls : Callability}
  {gl i j g proto : ObjectId} {strict : Bool} {src : String}
  {p : IntlGetter.Program} {k : Key} {v : V}

variable {q : String} {test : IntlGetter.Test}

def Checked (h : Heap S) (i j g : ObjectId) (q : String) : IntlGetter.Test → Prop
  | .accessor =>
    ∀ sys : Flow.System (Heap S) PropertyComposition.Invocation Unit, ∃ t,
      Runs sys (PropertyComposition.seq
        (IntrinsicProbe.bridge.lift id (equal j Part.setter.key .undef))
        (BuiltinProbeComposition.accessor i (key q) g)) h () t
  | .metadata f v => SlotTest.Tested (equal g (f.slot q).key v) h g (f.slot q)

theorem checked : Checked h i j g q test ↔ IntlGetter.Tested h i j g q test := by
  cases test with
  | accessor =>
    rw [Checked,IntlGetter.Tested]
    constructor
    · intro all
      obtain ⟨_,run⟩ := all (Flow.plain fun _ => .done ())
      obtain ⟨_,read,tryDelete⟩ := PropertyComposition.seq_iff.mp run
      obtain ⟨value,rfl⟩ := IntrinsicPlans.equal_iff.mp (IntrinsicProbe.embed_iff.mp read)
      exact ⟨value,BuiltinProbeComposition.removes.mp
        ⟨_,BuiltinProbeComposition.accessor_iff.mp tryDelete⟩⟩
    · rintro ⟨none,removed⟩ sys
      obtain ⟨t,done⟩ := BuiltinProbeComposition.removes.mpr removed
      exact ⟨t,PropertyComposition.seq_iff.mpr ⟨h,
        IntrinsicProbe.embed_iff.mpr (IntrinsicPlans.equal_iff.mpr ⟨none,rfl⟩),
        BuiltinProbeComposition.accessor_iff.mpr done⟩⟩
  | metadata f v =>
    exact SlotTest.tested (IntrinsicPlans.Checks.get _ _ _)

def callable (calls : Callability) (j g : ObjectId) : IntrinsicPlans.Code S Unit :=
  IntrinsicPlans.seq (equal j Part.getter.key (.object g))
    (IntrinsicPlans.ensure (decide (typeOf calls (.object g) = str "function")))

theorem callable_iff :
    Trace (callable calls j g) h () h ↔ Reads h j Part.getter.key (.object g) ∧
    typeOf calls (.object g) = str "function" := by
  have checks : IntrinsicPlans.Checks h (callable calls j g)
      (Reads h j Part.getter.key (.object g) ∧ typeOf calls (.object g) = str "function") :=
    IntrinsicPlans.Checks.both (IntrinsicPlans.Checks.get _ _ _) (IntrinsicPlans.Checks.test _)
  exact (IntrinsicPlans.Checks.trace checks).trans (and_iff_left rfl)

end JsProof.JSCert.Registered.GetterMetadata
