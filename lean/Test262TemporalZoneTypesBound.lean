import Test262TemporalZoneTypesRealm

/-!
A receiver is initialized before either table is built. Method lookup
is relative to its actual prototype and the internal-slot guard holds
before conversion sees the offending value.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w u t z : World S} {i j k fn : ObjectId} {r : Realm}
  {te : TypeErrorInfo} {p : Program} {b : Entry} {d strict : Bool} {v : V}

def Bound (r : Realm) (b : Entry) (i : ObjectId) (w : World S) :=
  b.fixture.isSome = true → Held r w b.point i

def Init (strict : Bool) (r : Realm) (b : Entry) (w : World S) (i : ObjectId) (t : World S) :=
  match b.fixture with
  | none => w = t
  | some a => Resolved strict w.heap r.root r.ctor (.ctor b.family.name) ∧
      r.calls r.ctor = true ∧ TemporalRound.Converted a b.point ∧
      Created r w b.point i t ∧ Held r t b.point i

theorem initial (strict : Bool) (h : Live r te fn b w) :
    ∃ i t, Init strict r b w i t ∧ Bound r b i t ∧ w.extendsHeap t := by
  cases e : b.fixture with
  | none =>
    exact ⟨0,w,by rw [Init,e],(fun q => by rw [e] at q;cases q),World.unchanged _⟩
  | some a =>
    have pt := TemporalRound.converted (converted e)
    obtain ⟨i,t,made,held,ext⟩ := TemporalRound.create r w pt.valid
    refine ⟨i,t,?_,fun _ => held,ext⟩
    rw [Init,e]
    exact ⟨TemporalBuiltin.resolved strict (.ctor h.ctor),h.construct,pt,made,held⟩

theorem Bound.more (h : Bound r b i w) (ext : w.extendsHeap t) : Bound r b i t :=
  fun eq => (h eq).more ext

theorem Bound.relative {m : Method} (h : Bound r (.relative m) i w) :
    TemporalRelativeZone.Ready r m i w := by
  cases m with
  | compare => exact True.intro
  | round | total => exact h rfl

theorem Bound.ready (h : Bound r b i w) (ok : b.proto = true) : Ready r w b.family i := by
  have loaded : b.fixture.isSome = true := by
    cases b <;> first | (rename_i arg; cases arg) | skip
    all_goals first | rfl | cases ok
  have good := (h loaded).ready
  rw [family] at good
  exact good

def Lookup (r : Realm) (b : Entry) (i : ObjectId) (w : World S) :=
  b.proto = true → ∀ call, Get call w.heap i (key b.name) (.object i) 2
    (.normal (.object r.fn),w.heap)

theorem member (h : Live r te fn b w) (held : Bound r b i w) : Lookup r b i w := by
  intro proto call
  have hit := h.slot (by intro eq;subst b;cases proto)
  rw [Entry.base,ite_eq_left proto] at hit
  obtain ⟨_,base,own⟩ := hit
  obtain ⟨_,_,_,_,node⟩ := held.ready proto
  exact ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

def Brand (b : Entry) (i : ObjectId) (arg : V) (w : World S) :=
  b.proto = true → ∀ (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
    enter w.slots (.require b.family) (.object i) [arg] w.heap k = k i [arg] w.heap

theorem Bound.brand (h : Bound r b i w) (arg : V) : Brand b i arg w :=
  fun proto _ k => Objects.Temporal.accepted (h.ready proto).branded _ _ k

end JsProof.Test262.TemporalZoneTypes
