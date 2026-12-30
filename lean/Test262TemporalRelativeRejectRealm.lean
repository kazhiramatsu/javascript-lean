import Test262TemporalRelativeRejectCase

/-!
Duration operands retain their original initialized slots. One live
realm witnesses the selected constructor, method and error identity.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeReject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.RelativeReject (Form fails Denied dispatch)
open TemporalInvalid (Realm Site Live Row Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag)
open GeneratorMeta (V key ascii guarded unpack)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm}
  {p : Program} {a : Action} {x : Text} {strict : Bool}

structure Home (r : Realm) (fn : ObjectId) (a : Action) (w : World S) : Prop where
  live : Live r a.method.site w
  clean : Pristine r fn w
  fields : TemporalTypes.Clean r w
  callable : r.calls r.ctor = true

theorem Home.keep (h : Home r fn a w) (ext : w.extendsHeap t) : Home r fn a t :=
  ⟨h.live.preserved ext,h.clean.more ext,h.fields.preserved ext,h.callable⟩

open TemporalDurationReject.Example (realm world global)
theorem exampleHeap (a : Action) : Home realm 11 a (world a.method.site) :=
  ⟨(global _).site,⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,
    ⟨{},rfl,rfl,fun _ => rfl⟩,rfl⟩

def DurationAt (r : Realm) (w : World S) (i : ObjectId) :=
  ∃ pt, Held r w pt i ∧ pt.payload.family = .duration ∧ pt.payload.valid = true

theorem DurationAt.more (atI : DurationAt r w i) (e : w.extendsHeap t) : DurationAt r t i := by
  obtain ⟨p,h,ok⟩ := atI
  exact ⟨p,h.more e,ok⟩

theorem DurationAt.ready (atI : DurationAt r w i) : TemporalInvalid.Ready r w .duration i := by
  obtain ⟨p,h,f,_⟩ := atI
  exact f ▸ h.ready

def Constructed (strict : Bool) (r : Realm) (w : World S) (x : Input) (i : ObjectId) (t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor "Duration") ∧
  r.calls r.ctor = true ∧ ∃ pt, TemporalRound.Converted x pt ∧ pt.payload.family = .duration ∧
    Created r w pt i t ∧ Held r t pt i

theorem create {y : Input} (strict : Bool) (h : Home r fn a w) (ok : prepared y = true) :
    ∃ i t, Constructed strict r w y i t ∧ DurationAt r t i ∧ w.extendsHeap t := by
  obtain ⟨fam,existsP⟩ := Bool.and_eq_true_iff.mp ok
  cases hit : TemporalRound.prepare y with
  | none => rw [hit] at existsP;cases existsP
  | some pt =>
    have input := TemporalRound.converted hit
    have family := input.family.trans (of_decide_eq_true fam)
    have root : TemporalBuiltin.ValueSlot w.heap r.root "Duration" r.ctor := by
      have ok := h.live.first
      cases e : a.method <;> rw [e] at ok <;> exact ok
    obtain ⟨i,t,made,held,ext⟩ := TemporalRound.create r w input.valid
    exact ⟨i,t,⟨TemporalBuiltin.resolved strict (.ctor root),h.callable,
      pt,input,family,made,held⟩,⟨pt,held,family,input.valid⟩,ext⟩

structure Operands (r : Realm) (w : World S) (i j : ObjectId) : Prop where
  first : DurationAt r w i
  second : DurationAt r w j

theorem Operands.more (pair : Operands r w i j) (keep : w.extendsHeap z) :
    Operands r z i j := ⟨pair.first.more keep,pair.second.more keep⟩

end JsProof.Test262.TemporalRelativeReject
