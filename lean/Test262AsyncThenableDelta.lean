import Test262AsyncThenableQueue

/-!
Counters are measured relative to the incoming state. Item events and the
snapshot at the actual observer are projected independently of the native
PromiseMethod claim ledger. The journal grows in source execution order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open PromiseMethod (Segment)

def increments : List Event → Nat
  | [] => 0
  | .increment::xs => increments xs + 1
  | _::xs => increments xs

def items : List Event → Rows
  | [] => []
  | .item i r::xs => (i,r)::items xs
  | _::xs => items xs

def samples : List Event → List Sample
  | [] => []
  | .inspect o::xs => o::samples xs
  | _::xs => samples xs

theorem increments_append (a b : List Event) :
    increments (a ++ b) = increments a + increments b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append,increments,ih,Nat.succ_add,Nat.add_succ]

theorem items_append (a b : List Event) : items (a ++ b) = items a ++ items b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.cons_append,items,ih]

theorem samples_append (a b : List Event) : samples (a ++ b) = samples a ++ samples b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.cons_append,samples,ih]

structure Account where
  count : Nat
  rows : Rows
  sample : Option Sample
  trace : List Event

def State.account (s : State) : Account := ⟨s.count,s.rows,s.sample,s.trace⟩

/-- Every sample can be placed at its own cut, even when other jobs
continue after the observer. Counts and rows exclude that suffix. -/
def Located (s : Account) (log : List Event) : Prop :=
  ∀ o ∈ samples log, ∃ before after, log = before ++ .inspect o :: after ∧
    o.count = s.count + increments before ∧
    o.rows.reverse = s.rows.reverse ++ items before

theorem Located.empty {s : Account} {log : List Event} (no : samples log = []) : Located s log := by
  intro x h
  rw [no] at h
  cases h

theorem Located.append {s t : Account} {a b : List Event}
    (n : t.count = s.count + increments a) (rows : t.rows.reverse = s.rows.reverse ++ items a)
    (left : Located s a) (right : Located t b) : Located s (a ++ b) := by
  intro o member
  rw [samples_append] at member
  rcases List.mem_append.mp member with first | second
  · obtain ⟨pre,post,split,count,order⟩ := left o first
    exact ⟨pre,post ++ b,by rw [split,List.append_assoc]; rfl,count,order⟩
  · obtain ⟨pre,post,split,count,order⟩ := right o second
    refine ⟨a ++ pre,post,?_,?_,?_⟩
    · rw [split,List.append_assoc]
    · rw [count,n,increments_append,Nat.add_assoc]
    · rw [order,rows,items_append,List.append_assoc]

def Growth (s t : Account) : Prop :=
  ∃ log, t.trace = s.trace ++ log ∧ t.count = s.count + increments log ∧
    t.rows.reverse = s.rows.reverse ++ items log ∧
    t.sample.toList = s.sample.toList ++ samples log ∧ Located s log

theorem Growth.refl (s : Account) : Growth s s :=
  ⟨[],(List.append_nil _).symm,rfl,(List.append_nil _).symm,(List.append_nil _).symm,.empty rfl⟩

theorem Growth.trans {s t u : Account} (a : Growth s t) (b : Growth t u) : Growth s u := by
  obtain ⟨x,tx,cx,ix,sx,px⟩ := a
  obtain ⟨y,ty,cy,iy,sy,py⟩ := b
  refine ⟨x ++ y,?_,?_,?_,?_,Located.append cx ix px py⟩
  · rw [ty,tx,List.append_assoc]
  · rw [cy,cx,increments_append,Nat.add_assoc]
  · rw [iy,ix,items_append,List.append_assoc]
  · rw [sy,sx,samples_append,List.append_assoc]

structure Step (s t : State) : Prop where
  native : Segment s.world t.world
  trace : Growth s.account t.account

theorem Step.refl (s : State) : Step s s := ⟨.refl _,.refl _⟩

theorem Step.trans {s t u : State} (a : Step s t) (b : Step t u) : Step s u :=
  ⟨a.native.trans b.native,a.trace.trans b.trace⟩

theorem Step.note (s : State) (e : Event) (n : increments [e] = 0) (r : items [e] = [])
    (o : samples [e] = []) : Step s (s.log e) := by
  refine ⟨.refl _,⟨[e],rfl,?_,?_,?_,.empty o⟩⟩
  · rw [n]; rfl
  · rw [r,List.append_nil]; rfl
  · rw [o,List.append_nil]; rfl

theorem Step.inc (s : State) : Step s (({s with count := s.count+1} : State).log .increment) :=
  ⟨.refl _,⟨[.increment],rfl,rfl,(List.append_nil _).symm,(List.append_nil _).symm,.empty rfl⟩⟩

theorem Step.receive (s : State) (i : Nat) (r : Async.Outcome) : Step s (s.receive i r) :=
  ⟨.refl _,⟨[.item i r],rfl,rfl,List.reverse_cons,(List.append_nil _).symm,.empty rfl⟩⟩

theorem Step.snapshot {s : State} (empty : s.sample = none) (r : Async.Outcome) :
    Step s (s.snapshot (s.sampleNow r)) := by
  let o := s.sampleNow r
  refine ⟨.refl _,⟨[.inspect o],rfl,rfl,(List.append_nil _).symm,?_,?_⟩⟩
  · change [o] = s.sample.toList ++ [o]
    rw [empty]
    rfl
  · intro x h
    change x ∈ [o] at h
    cases h with
    | head => exact ⟨[],[],rfl,rfl,(List.append_nil _).symm⟩
    | tail _ h => cases h

theorem Step.replace {s : State} {w : PromiseMethod.World} (m : Segment s.world w) :
    Step s (s.replace w) := ⟨m,.refl _⟩

theorem Step.allocate (s : State) : Step s s.allocate := replace (Segment.allocate s.world)

theorem Step.executor (s : State) : Step s s.executor :=
  (allocate s).trans (note _ _ rfl rfl rfl)

theorem Step.dispatch (s : State) (id : Nat) (v : Async.Value) : Step s (s.dispatch id v) :=
  (replace ((Segment.log s.world (.dispatch id v) rfl (fun _ => rfl)).trans
    (Segment.issue _))).trans (note _ _ rfl rfl rfl)

theorem Step.report (s : State) (v : Async.Value) : Step s (s.report v) :=
  (replace (Segment.report s.world v)).trans (note _ _ rfl rfl rfl)

theorem Step.check (s : State) (ok : Bool) : Step s (s.check ok) :=
  replace (Segment.check s.world ok)

end JsProof.Test262.AsyncThenable
