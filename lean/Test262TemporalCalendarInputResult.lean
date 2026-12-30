import Test262TemporalCalendarInputRealm

/-!
The slot projection and the property access meet at the fresh object.
Lookup walks the prototype and invokes the registered getter with the
result itself as receiver. Its slot must resolve to the mandatory ID.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendar (Cell Row Sample)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarInput (usesISO rejected)

variable {S : Type} {r : Realm} {q : Route} {i j : ObjectId} {w u t : World S}
  {a : Intrinsics} {x y : Text} {v : Payload} {strict : Bool} {f : Fault} {env : CalendarId.Host}

/-- Under the ISO result, normalized constructor arguments use the same
    slot value as an explicit undefined calendar. The instance method
    preserves every other slot of its receiver. -/
inductive Prepared (w : World S) (i : ObjectId) : Route → Payload → Prop where
  | position {f l d v} : calendarIndex f = some l.length →
      Input.Valid ⟨f,l ++ .missing::d⟩ v → Prepared w i (.ctor f l d) v
  | receiver {input v} : w.internal i = some v → Prepared w i (.instanceCall input) v

theorem prepare (h : Context r a q i w) :
    ∃ v, Prepared w i q v ∧ v.family = q.site.family ∧ v.valid = true := by
  cases q with
  | ctor f l d =>
    have trial := h.site.trials ⟨.position l d,true⟩ (.head _)
    obtain ⟨index,v,valid⟩ := TemporalFuture.position (f := f) (left := l) (right := d)
      ((Bool.and_eq_true _ _).mp trial).2
    exact ⟨_,.position index valid,valid.2.2⟩
  | instanceCall x =>
    obtain ⟨v,slot,fam,valid,_⟩ := h.call.shared (.inr rfl)
    exact ⟨v,.receiver slot,fam,valid⟩

def ID (w : World S) (a : Intrinsics) (j : ObjectId) :=
  TemporalSlot.lookup w j = some ISO.isoId ∧
    ∀ call, Get call w.heap j (key "calendarId") (.object j) 2 (call a.getter (.object j) [] w.heap)

def Result (r : Realm) (a : Intrinsics) (q : Route) (w : World S) (v : Payload)
    (j : ObjectId) (t : World S) :=
  v.family = q.site.family ∧ w.create r.prototype v = some (j,t) ∧
    w.Created r.prototype v j t ∧ ID t a j

theorem id_slot (has : (calendarIndex v.family).isSome = true) :
    TemporalSlot.calendar v = some ISO.isoId := by
  cases v <;> first | rfl | cases has

theorem fresh (h : Context r a q i w) (fam : v.family = q.site.family) (valid : v.valid = true) :
    ∃ j t, Result r a q w v j t ∧ w.extendsHeap t := by
  obtain ⟨j,t,hit,created⟩ := World.created w r.prototype valid
  have saved := created
  obtain ⟨_,_,node,slot,_,_,wt⟩ := created
  have present := h.site.dates
  have getter := (h.live.more wt).getter
  rw [← fam] at present getter
  obtain ⟨_,base,own⟩ := getter
  refine ⟨j,t,⟨fam,hit,saved,?_,?_⟩,wt⟩
  · rw [TemporalSlot.lookup,slot]
    exact id_slot present
  · exact fun _ => ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.getter⟩

def Dispatch (strict : Bool) (r : Realm) (q : Route) (i : ObjectId) (args : List V) (w : World S) :=
  TemporalFuture.Resolved strict r q.site i w ∧ (q.method = true →
    ∀ (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
      enter w.slots (.require q.site.family) (.object i) args w.heap k = k i args w.heap)

theorem dispatch (h : Context r a q i w) (strict : Bool) (args : List V) :
    Dispatch strict r q i args w := by
  refine ⟨h.resolved strict,?_⟩
  intro method A k
  have member : q.site.op.member = true := by cases q <;> first | rfl | cases method
  exact accepted (h.call.shared (.inr member)).branded args w.heap k

end JsProof.Test262.TemporalCalendarInput
