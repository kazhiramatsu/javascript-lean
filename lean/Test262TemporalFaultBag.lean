import Test262TemporalFaultSyntax

/-!
The parser records the one optional own undefined property separately.
It has a descriptor even when its Get result agrees with a missing key.
An ordinary empty prototype is required by the calling realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalFault
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Realm Live)
open TemporalTypes (Part Atom)

def source (b : Input) : TemporalMerge.Source
  | .calendar => b.calendar.map fun s => .text (GeneratorMeta.ascii s.name)
  | .hour => b.hour.map fun n => .int n
  | .timeZone => b.zone.map fun z => .text (GeneratorMeta.ascii z.name)
  | k => TemporalMerge.property b.fields k

def plain (b : Input) := TemporalMerge.bag (source b)

def literal (r : Realm) (b : Input) : Object :=
  let o := TemporalTypes.build r.base (plain b)
  match b.explicit with
  | some k => o.put k.key (.data .undef true true true)
  | none => o

def own (b : Input) (k : Part) : Option Descriptor :=
  if b.explicit = some k then some (.data .undef true true true)
  else (source b k).map Atom.data

theorem descriptor (r : Realm) (b : Input) (k : Part) :
    (literal r b).own k.key = own b k := by
  have base := TemporalTypes.owns r.base (plain b) k
  rw [plain,TemporalMerge.lookup] at base
  unfold literal own
  cases v : b.explicit with
  | none => exact base
  | some j =>
    by_cases eq : k = j
    · subst k
      rw [ite_eq_left rfl]
      exact Object.own_put _ _ _
    · have ne : some j ≠ some k := fun h => eq (Option.some.inj h).symm
      rw [ite_eq_right ne]
      exact (Object.own_put_other _ (TemporalTypes.apart eq) _).trans base

theorem parent (r : Realm) (b : Input) : (literal r b).prototype = some r.objectProto := by
  unfold literal
  cases b.explicit <;> exact TemporalTypes.parent r.base _

def unique (b : Input) := match b.explicit with
  | none => true
  | some k => (source b k).isNone

variable {S : Type} {w u : World S} {r : Realm} {b : Input} {i : ObjectId}

theorem read (clean : TemporalTypes.Clean r.base w) (node : w.heap.node i = some (literal r b))
    (ok : unique b) (k : Part) : TemporalTypes.Seen w i k (source b k) := by
  intro call
  have h := descriptor r b k
  unfold own at h
  split at h
  · next hv =>
    unfold unique at ok
    rw [hv] at ok
    change (source b k).isNone = true at ok
    cases found : source b k with
    | none => exact ⟨_,Search.own node h,Objects.Read.data⟩
    | some x => rw [found] at ok; contradiction
  · cases found : source b k with
    | some x =>
      rw [found] at h
      exact ⟨_,Search.own node h,Objects.Read.data⟩
    | none =>
      rw [found] at h
      obtain ⟨o,base,last,empty⟩ := clean
      exact ⟨_,Search.parent node h (parent r b) (Search.missing base (empty k) last),
        Objects.Read.absent⟩

structure Made (r : Realm) (b : Input) (w : World S) (i : ObjectId) (u : World S) : Prop where
  fresh : w.heap.node i = none
  index : i = w.heap.nodes.length
  created : u = w.push (literal r b) none
  ownKeys : ∀ k, (literal r b).own k.key = own b k
  reads : ∀ k, TemporalTypes.Seen u i k (source b k)
  kept : w.extendsHeap u

theorem make (clean : TemporalTypes.Clean r.base w) (ok : unique b) :
    ∃ i u, Made r b w i u := by
  obtain ⟨fresh,node,_,ex⟩ := w.push_state (literal r b) none
  exact ⟨_,_,fresh,rfl,rfl,descriptor r b,read (clean.preserved ex) node ok,ex⟩

end JsProof.Test262.TemporalFault
