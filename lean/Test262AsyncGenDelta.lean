import Test262AsyncPost

/-!
Observable state for the direct and delegated for-await interpreters.
A pull with done=true is an operation but fetches no element. Counting a
successful loop body is separate from fetching its input. In particular,
the pull which leads to an abrupt binding still consumes a value.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen

def tally (weight : Bool → Nat) : List Event → Nat
  | [] => 0
  | .pull done :: rest => weight done + tally weight rest
  | _ :: rest => tally weight rest

def pulls := tally (fun _ => 1)
def fetched := tally (fun done => if done then 0 else 1)

theorem tally_append (weight : Bool → Nat) (xs ys : List Event) :
    tally weight (xs ++ ys) = tally weight xs + tally weight ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons e xs ih =>
    cases e <;> simp only [List.cons_append,tally,ih,Nat.add_assoc]

theorem pulls_append (xs ys : List Event) : pulls (xs ++ ys) = pulls xs + pulls ys :=
  tally_append _ xs ys

theorem fetched_append (xs ys : List Event) :
    fetched (xs ++ ys) = fetched xs + fetched ys := tally_append _ xs ys

-- Only the fields below and the promise state participate in this
-- observation. Phase changes, inner cursor movement and outstanding
-- generator requests remain available in the actual underlying world.
structure Record where
  remaining : List Item
  count : Nat
  nextObject : Nat
  results : List (Nat × IteratorResult)
  faults : List (Nat × Fault)
  host : Async.Runtime
  trace : List Event

def World.record (s : World) : Record :=
  ⟨s.remaining,s.count,s.nextObject,s.results,s.faults,s.host,s.trace⟩

-- One initial pull starts the loop. Further pulls follow a successful body
-- and its count increment. 'initial' records the former contribution only.
structure Delta (initial : Nat) (s t : Record) : Prop where
  objects : s.nextObject ≤ t.nextObject
  results : ∃ newResults, t.results = newResults ++ s.results
  faults : ∃ newFaults, t.faults = newFaults ++ s.faults
  host : Async.Effects s.host t.host
  events : ∃ delta, t.trace = s.trace ++ delta ∧
    t.count + initial = s.count + pulls delta ∧
    t.remaining = s.remaining.drop (pulls delta) ∧
    t.remaining.length + fetched delta = s.remaining.length

structure Block (initial : Nat) (s t : Record) (ps pt : Async.State Tag) : Prop where
  effects : Delta initial s t
  tasks : Async.Local ps pt

abbrev Segment (initial : Nat) (s t : World) :=
  Block initial s.record t.record s.tasks t.tasks

variable {s t u : Record} {a b : Nat} {ps pt pu : Async.State Tag}

theorem Delta.refl (s : Record) : Delta 0 s s :=
  ⟨Nat.le_refl _,⟨[],rfl⟩,⟨[],rfl⟩,Async.Effects.refl _,
    ⟨[],(List.append_nil _).symm,rfl,rfl,rfl⟩⟩

theorem Delta.trans (x : Delta a s t) (y : Delta b t u) : Delta (a+b) s u := by
  obtain ⟨rs,earlier⟩ := x.results
  obtain ⟨rt,later⟩ := y.results
  obtain ⟨fs,first⟩ := x.faults
  obtain ⟨ft,last⟩ := y.faults
  obtain ⟨l,tr,c,d,n⟩ := x.events
  obtain ⟨r,tr',c',d',n'⟩ := y.events
  refine ⟨Nat.le_trans x.objects y.objects,⟨rt ++ rs,?_⟩,⟨ft ++ fs,?_⟩,
    x.host.trans y.host,⟨l ++ r,?_,?_,?_,?_⟩⟩
  · rw [later,earlier,List.append_assoc]
  · rw [last,first,List.append_assoc]
  · rw [tr',tr,List.append_assoc]
  · rw [Nat.add_comm a b,← Nat.add_assoc,c',Nat.add_right_comm,c,pulls_append,Nat.add_assoc]
  · rw [d',d,List.drop_drop,pulls_append]
  · rw [fetched_append,Nat.add_comm (fetched l),← Nat.add_assoc,n',n]

theorem Block.trans (x : Block a s t ps pt) (y : Block b t u pt pu) :
    Block (a+b) s u ps pu := ⟨x.effects.trans y.effects,x.tasks.trans y.tasks⟩

theorem Block.thenPull (x : Block 0 s t ps pt) (y : Block 1 t u pt pu) :
    Block 1 s u ps pu := x.trans y

theorem Block.counted {w v : World}
    (h : Segment 1 { w with count := w.count+1 } v) : Segment 0 w v := by
  obtain ⟨e,tr,c,d,n⟩ := h.effects.events
  refine ⟨⟨h.effects.objects,h.effects.results,h.effects.faults,h.effects.host,
    ⟨e,tr,?_,d,n⟩⟩,h.tasks⟩
  change v.count + 1 = w.count + 1 + pulls e at c
  rw [Nat.add_right_comm w.count] at c
  exact Nat.succ.inj c

theorem Segment.refl (s : World) : Segment 0 s s := ⟨Delta.refl _,Async.Local.refl _⟩

theorem Segment.alloc (s : World) : Segment 0 s s.alloc :=
  ⟨Delta.refl _,Async.Local.alloc _⟩

theorem Segment.push (s : World) (e : Event)
    (ne : pulls [e] = 0) (empty : fetched [e] = 0) : Segment 0 s (s.push e) := by
  refine ⟨⟨Nat.le_refl _,⟨[],rfl⟩,⟨[],rfl⟩,Async.Effects.refl _,
    ⟨[e],rfl,?_,?_,?_⟩⟩,Async.Local.refl _⟩
  · rw [ne]; rfl
  · rw [ne]; rfl
  · rw [empty]; rfl

theorem Segment.pulled (s : World) :
    Segment 1 s { (s.push (.pull s.remaining.head?.isNone)) with remaining := s.remaining.tail } := by
  refine ⟨⟨Nat.le_refl _,⟨[],rfl⟩,⟨[],rfl⟩,Async.Effects.refl _,
    ⟨[.pull s.remaining.head?.isNone],rfl,rfl,?_,?_⟩⟩,Async.Local.refl _⟩
  · change s.remaining.tail = s.remaining.drop 1
    cases s.remaining <;> rfl
  · change s.remaining.tail.length + fetched [.pull s.remaining.head?.isNone] =
      s.remaining.length
    cases s.remaining <;> rfl

theorem Segment.newObject (s : World) :
    Segment 0 s { s with nextObject := s.nextObject+1 } :=
  ⟨⟨Nat.le_succ _,⟨[],rfl⟩,⟨[],rfl⟩,Async.Effects.refl _,(Delta.refl s.record).events⟩,Async.Local.refl _⟩

theorem Segment.result (s : World) (key : Nat) (r : IteratorResult) :
    Segment 0 s { s with results := (key,r) :: s.results } :=
  ⟨⟨Nat.le_refl _,⟨[(key,r)],rfl⟩,⟨[],rfl⟩,Async.Effects.refl _,(Delta.refl s.record).events⟩,
    Async.Local.refl _⟩

theorem Segment.iterResult (s : World) (v : Async.Value) (done : Bool) :
    Segment 0 s (s.iterResult v done) :=
  ⟨⟨Nat.le_succ _,⟨[(s.nextObject,⟨v,done⟩)],rfl⟩,⟨[],rfl⟩,
    Async.Effects.refl _,(Delta.refl s.record).events⟩,Async.Local.refl _⟩

theorem Segment.fault (s : World) (e : Fault) :
    Segment 0 s { s with nextObject := s.nextObject+1, faults := (s.nextObject,e) :: s.faults } :=
  ⟨⟨Nat.le_succ _,⟨[],rfl⟩,⟨[(s.nextObject,e)],rfl⟩,
    Async.Effects.refl _,(Delta.refl s.record).events⟩,Async.Local.refl _⟩

theorem Segment.check (s : World) (ok : Bool) (kind : String) :
    Segment 0 s (s.check ok kind) :=
  ⟨⟨Nat.le_refl _,⟨[],rfl⟩,⟨[],rfl⟩,(Async.Segment.check _ ok).toEffects,
    (Delta.refl s.record).events⟩,Async.Local.refl _⟩

theorem Segment.report (s : World) (v : Async.Value) :
    Segment 0 s (s.report v) :=
  ⟨⟨Nat.le_refl _,⟨[],rfl⟩,⟨[],rfl⟩,(Async.Segment.report _ v).toEffects,
    (Delta.refl s.record).events⟩,Async.Local.refl _⟩

theorem Segment.settle {s t : World} {id : Nat} {r : Async.Outcome}
    (h : s.settle id r = some t) : Segment 0 s t := by
  unfold World.settle at h
  obtain ⟨_,done,h⟩ := Async.bind_some h
  cases h
  exact ⟨Delta.refl _,Async.Local.settle done⟩

theorem Segment.subscribe {s t : World} {id : Nat} {k : Tag}
    (h : s.subscribe id k = some t) : Segment 0 s t := by
  unfold World.subscribe at h
  obtain ⟨_,done,h⟩ := Async.bind_some h
  cases h
  exact ⟨Delta.refl _,Async.Local.subscribe done⟩

theorem Segment.reject {s t : World} {id : Nat} {e : Fault}
    (h : s.reject id e = some t) : Segment 0 s t := by
  unfold World.reject at h
  exact (fault s e).trans (settle h)

end JsProof.Test262.AsyncGen
