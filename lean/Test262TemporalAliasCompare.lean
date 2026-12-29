import Test262TemporalAliasVisit

/-!
In the equal-input branch the two operands agree on the full ISO
reference date or UTC instant, as well as the stored calendar. The
method comparison can therefore stop before any calendar-unit search.
Each successful distance call returns its own zero Duration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)

def same (x y : Cell) : Bool :=
  decide (x.calendar = y.calendar) && decide (x.data = y.data)

theorem same_iff {x y : Cell} : same x y = true ↔ x = y := by
  rcases x with ⟨a,c⟩
  rcases y with ⟨b,d⟩
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp h
    have a1 : c = d := of_decide_eq_true e
    have a2 : a = b := of_decide_eq_true f
    cases a1
    cases a2
    rfl
  · cases h
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,decide_eq_true rfl⟩

def distance (op : Compare) (x y : Cell) : Option Duration :=
  let (start,finish) := if op = .since then (y,x) else (x,y)
  if op ≠ .equals ∧ same start finish then some {} else none

def blank (d : Duration) := d.fields.all (fun n => decide (n = 0))

theorem noDistance {op : Compare} (different : op ≠ .equals) (x : Cell) :
    distance op x x = some {} := by
  unfold distance
  have swapped : (if op = .since then (x,x) else (x,x)) = (x,x) := by split <;> rfl
  rw [swapped]
  exact ite_eq_left ⟨different,same_iff.mpr rfl⟩

variable {S : Type} {r : Realm} {x : Cell} {op : Compare} {w u t : Snapshot S}
  {i : ObjectId} {a : Pair}

inductive OutcomeOf (r : Realm) (x : Cell) (w : Snapshot S) : Compare → Snapshot S → Prop where
  | equal (yes : same x x) : OutcomeOf r x w .equals w
  | units {op d j v}
      (result : distance op x x = some d)
      (object : World.Created w.world r.prototype (.duration d) j v)
      (getter : "blank" ∈ TemporalAPI.getters "Duration")
      (zero : blank d) : OutcomeOf r x w op (added w v)

theorem returned (r : Realm) (w : Snapshot S) (x : Cell) (op : Compare) :
    ∃ t, OutcomeOf r x w op t ∧ Extend w t := by
  by_cases eq : op = .equals
  · cases eq
    exact ⟨w,.equal (same_iff.mpr rfl),Extend.refl _⟩
  · have ok : (Payload.duration {}).valid := by decide
    obtain ⟨j,v,_,made⟩ := World.created w.world r.prototype ok
    exact ⟨_,.units (noDistance eq x) made (TemporalGetter.member (by decide)) rfl,
      addedKeeps made.2.2.2.2.2.2⟩

structure Invoke (r : Realm) (i : ObjectId) (x : Cell) (op : Compare) (w t : Snapshot S) : Prop where
  receiver : Holds r.prototype w i x
  result : ∃ j v, Created r.prototype w x j v ∧ j ≠ i ∧ Holds r.prototype v i x ∧ OutcomeOf r x v op t
  remains : Holds r.prototype t i x
  keeps : Extend w t

theorem invoke (rx : Holds r.prototype w i x) (ok : x.valid) (op : Compare) :
    ∃ t, Invoke r i x op w t := by
  obtain ⟨j,u,other⟩ := Alias.create r.prototype w ok
  have diff : j ≠ i := by
    intro equal
    have fresh := other.iso.2.1
    rw [equal,rx.node] at fresh
    contradiction
  obtain ⟨v,done,ex⟩ := returned r u x op
  have kept := other.keeps.trans ex
  exact ⟨_,rx,⟨j,u,other,diff,rx.keep other.keeps,done⟩,rx.keep kept,kept⟩

structure Compared (r : Realm) (i : ObjectId) (x : Cell) (op : Compare) (a : Pair)
    (w t : Snapshot S) : Prop where
  callbacks : ∃ b j s v, Ready r a w b j s ∧ Invoke r i x op s v ∧
    IntrinsicOwn.Reads v.world.heap j (Assign.indexKey 1) (.object b) ∧
    (∀ k, TemporalTypes.Seen v.world b k (a.bag.properties k)) ∧ Invoke r i x op v t
  keeps : Extend w t

theorem comparePair {f : Family} (clean : TemporalTypes.Clean r w.world)
    (rx : Holds r.prototype w i x) (h : Shared a f x) (op : Compare) :
    ∃ t, Compared r i x op a w t := by
  obtain ⟨b,j,s,start⟩ := ready a clean
  obtain ⟨v,first⟩ := invoke (rx.keep start.keeps) h.bag.valid op
  obtain ⟨t,second⟩ := invoke first.remains h.bag.valid op
  obtain ⟨read,bag⟩ := start.later v first.keeps
  exact ⟨_,⟨b,j,s,v,start,first,read,bag,second⟩,start.keeps.trans (first.keeps.trans second.keeps)⟩

end JsProof.Test262.TemporalAlias
