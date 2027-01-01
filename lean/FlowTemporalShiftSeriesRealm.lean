import FlowTemporalShiftSeriesInput
import FlowTemporalDeltaSlots

/-!
Check the three realm entries and callable flags separately, in addition to
reading the constructor or factory path selected by the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeriesComposition
open Objects Objects.Temporal TemporalShiftSeries
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make fresh lookup Env reserve)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
  {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
  {b : Base} {arg : Operand} {q : Query} {p : TemporalShiftSeries.Program} {xs : Bag} {text : Text}
  {m : Host} {loc : Locations} {name : String} {val : V} {sys : Machine S}

open TemporalInvalidComposition (ready ready_iff)
open TemporalDeltaComposition (holder held_iff)
open TemporalWorld (path_step)

def descriptor (i : ObjectId) (k : Key) (d : Descriptor) : Code S Unit :=
  .read fun w => ensure (decide (((w.heap.node i).bind (·.own k)) = some d))

theorem descriptor_iff {k : Key} {d : Descriptor} :
    Flow.Runs sys (descriptor i k d) w () t ↔ IntrinsicOwn.HasSlot w.heap i k d ∧ w = t := by
  rw [descriptor,Flow.Runs.read_iff,ensure_iff,decide_eq_true_eq]
  refine and_congr_left' ⟨?_,?_⟩
  · intro h
    cases hit : w.heap.node i <;> rw [hit] at h
    · cases h
    exact ⟨_,hit,h⟩
  · rintro ⟨_,hit,h⟩
    rw [hit]
    exact h

theorem descriptor_step {k : Key} {d : Descriptor} {A : Type} {tail : Code S A} {out : A} :
    Flow.Runs sys (seq (descriptor i k d) tail) w out t ↔
      IntrinsicOwn.HasSlot w.heap i k d ∧ Flow.Runs sys tail w out t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,step,rest⟩
    obtain ⟨h,rfl⟩ := descriptor_iff.mp step
    exact ⟨h,rest⟩
  · exact fun ⟨h,rest⟩ => ⟨_,descriptor_iff.mpr ⟨h,rfl⟩,rest⟩

def api (m : Host) (f : Family) : Code S Unit :=
  seq (descriptor m.base.root (key f.name) (.data (.object (m.ctor f)) true false true)) <|
    seq (descriptor (m.ctor f) (key "prototype")
      (.data (.object (m.base.prototype f)) false false false)) <|
      seq (descriptor (m.ctor f) (key "from")
        (.data (.object (m.factory f)) true false true)) <|
        seq (ensure (m.base.calls (m.ctor f))) (ensure (m.base.calls (m.factory f)))

theorem api_iff : Flow.Runs sys (api m f) w () t ↔ Api m f w ∧ w = t := by
  rw [api,descriptor_step,descriptor_step,descriptor_step,test_step,ensure_iff]
  exact ⟨fun ⟨root,proto,factory,ctor,callable,same⟩ =>
    ⟨⟨root,proto,factory,ctor,callable⟩,same⟩,
    fun ⟨h,same⟩ => ⟨h.root,h.proto,h.static,h.callable.1,h.callable.2,same⟩⟩

def resolve (strict : Bool) (m : Host) (a : Init) : Code S Unit :=
  match a with
  | .direct (.construct arg) =>
    TemporalWorld.path strict {} m.base.root (m.ctor arg.family) (.ctor arg.family.name)
  | _ => TemporalWorld.path strict {} m.base.root (m.factory a.family)
      (.method a.family.name false "from")

theorem path_iff : Flow.Runs sys (resolve strict m a) w () t ↔
    Path strict m w a ∧ w = t := by
  cases a with
  | direct src => cases src <;> simp only [resolve,Path,TemporalWorld.path_iff]
  | span | fields => simp only [resolve,Path,TemporalWorld.path_iff]

def stored (r : Realm) (i : ObjectId) (x : Payload) : Code S Unit := holder r ⟨x,0⟩ i

theorem stored_iff : Flow.Runs sys (stored r i x) w () t ↔ Stored r w i x ∧ w = t := by
  rw [stored,held_iff]
  refine and_congr_left' ⟨?_,fun h => ⟨h.ready,h.slot⟩⟩
  intro h
  obtain ⟨_,_,_,_,node⟩ := h.ready
  exact ⟨TemporalDeltaComposition.valid h,h.slot,node⟩

def make (r : Realm) (x : Payload) : Code S ObjectId := TemporalFields.create r.prototype x

theorem make_iff : Flow.Runs sys (make r x) w i t ↔ Make r w x i t := by
  rw [make,TemporalFields.create_iff]
  exact ⟨fun ⟨init,ok⟩ => ⟨init,ok⟩,fun h => ⟨h.result,h.created⟩⟩

end JsProof.Test262.TemporalShiftSeriesComposition
