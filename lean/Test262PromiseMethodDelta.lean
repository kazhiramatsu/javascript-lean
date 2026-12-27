import Test262PromiseMethodExec

/-!
Every non-ignored resolver call changes one flag from false to true.
Recording the exact equality between that change and an event count makes
the at-most-once property compose across arbitrary jobs and delayed calls.
The same trace recovers every element pushed to the sequence array.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod

def wins (key : Nat) : List Event → Nat
  | [] => 0
  | .claim cap _ :: rest => (if cap.token = key then 1 else 0) + wins key rest
  | _ :: rest => wins key rest

def pushes : List Event → List Async.Value
  | [] => []
  | .push v :: rest => v :: pushes rest
  | _ :: rest => pushes rest

theorem wins_append (key : Nat) (a b : List Event) :
    wins key (a ++ b) = wins key a + wins key b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => cases x <;> simp only [List.cons_append,wins,ih,Nat.add_assoc]

theorem pushes_append (a b : List Event) :
    pushes (a ++ b) = pushes a ++ pushes b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.cons_append,pushes,ih]

def used (claimed : List Nat) (key : Nat) : Nat :=
  if claimed.contains key then 1 else 0

theorem used_le (claims : List Nat) (id : Nat) : used claims id ≤ 1 := by
  unfold used
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem newly_used {xs : List Nat} {id : Nat} (fresh : xs.contains id = false) (key : Nat) :
    used (id :: xs) key = used xs key + (if id = key then 1 else 0) := by
  unfold used
  rw [List.contains_cons]
  by_cases same : id = key
  · subst key
    rw [show (id == id) = true from Nat.beq_refl _,fresh,ite_eq_left rfl]
    rfl
  · have other : (key == id) = false := by
      cases h : key == id
      · rfl
      · exact False.elim (same (Nat.eq_of_beq_eq_true h).symm)
    simp only [other,Bool.false_or,ite_eq_right same,Nat.add_zero]

structure Record where
  host : Async.Runtime
  pair : Nat
  claimed : List Nat
  nextObject : Nat
  sequence : List Async.Value
  trace : List Event

def World.record (s : World) : Record :=
  ⟨s.host,s.nextPair,s.claimed,s.nextObject,s.sequence,s.trace⟩

structure Delta (s t : Record) : Prop where
  host : Async.Effects s.host t.host
  pairs : s.pair ≤ t.pair
  objects : s.nextObject ≤ t.nextObject
  events : ∃ log, t.trace = s.trace ++ log ∧ t.sequence = s.sequence ++ pushes log ∧
    ∀ key, used t.claimed key = used s.claimed key + wins key log

structure Block (s t : Record) (ps pt : Async.State Tag) : Prop where
  effects : Delta s t
  tasks : Async.Local ps pt

abbrev Segment (s t : World) := Block s.record t.record s.tasks t.tasks

variable {a b c : Record} {pa pb pc : Async.State Tag}

theorem Delta.refl (s : Record) : Delta s s :=
  ⟨.refl _,Nat.le_refl _,Nat.le_refl _,
    ⟨[],(List.append_nil _).symm,(List.append_nil _).symm,fun _ => rfl⟩⟩

theorem Delta.trans (first : Delta a b) (second : Delta b c) : Delta a c := by
  obtain ⟨x,tr,seq,counts⟩ := first.events
  obtain ⟨y,tr',seq',counts'⟩ := second.events
  refine ⟨first.host.trans second.host,Nat.le_trans first.pairs second.pairs,
    Nat.le_trans first.objects second.objects,⟨x ++ y,?_,?_,?_⟩⟩
  · rw [tr',tr,List.append_assoc]
  · rw [seq',seq,pushes_append,List.append_assoc]
  · intro key
    rw [counts',counts,wins_append,Nat.add_assoc]

theorem Block.trans (first : Block a b pa pb) (second : Block b c pb pc) : Block a c pa pc :=
  ⟨first.effects.trans second.effects,first.tasks.trans second.tasks⟩

theorem Delta.winners (effects : Delta a b) :
    ∃ log, b.trace = a.trace ++ log ∧ b.sequence = a.sequence ++ pushes log ∧
      ∀ key, used a.claimed key + wins key log ≤ 1 := by
  obtain ⟨log,tr,seq,counts⟩ := effects.events
  exact ⟨log,tr,seq,fun key => by rw [← counts]; exact used_le _ _⟩

theorem Segment.refl (s : World) : Segment s s := ⟨.refl _,.refl _⟩

theorem Segment.issue (s : World) : Segment s s.issue :=
  ⟨⟨.refl _,Nat.le_succ _,Nat.le_refl _,(Delta.refl s.record).events⟩,.refl _⟩

theorem Segment.allocate (s : World) : Segment s s.allocate := ⟨(issue s).effects,.alloc _⟩

theorem Segment.object (s : World) : Segment s { s with nextObject := s.nextObject+1 } :=
  ⟨⟨.refl _,Nat.le_refl _,Nat.le_succ _,(Delta.refl s.record).events⟩,.refl _⟩

theorem Segment.host (s : World) {t : Async.Runtime} (h : Async.Effects s.host t) :
    Segment s { s with host := t } :=
  ⟨⟨h,Nat.le_refl _,Nat.le_refl _,(Delta.refl s.record).events⟩,.refl _⟩

theorem Segment.report (s : World) (v : Async.Value) : Segment s (s.report v) :=
  host s (Async.Segment.report _ v).toEffects

theorem Segment.check (s : World) (ok : Bool) : Segment s (s.check ok) :=
  host s (Async.Segment.check _ ok).toEffects

theorem Segment.log (s : World) (e : Event) (seq : pushes [e] = [])
    (silent : ∀ key, wins key [e] = 0) : Segment s (s.log e) := by
  refine ⟨⟨.refl _,Nat.le_refl _,Nat.le_refl _,⟨[e],rfl,?_,?_⟩⟩,.refl _⟩
  · rw [seq,List.append_nil]; rfl
  · intro key
    rw [silent]
    rfl

theorem Segment.claim {s : World} {cap : Pair} (r : Async.Outcome)
    (first : s.claimed.contains cap.token = false) : Segment s (s.claim cap r) :=
  ⟨⟨.refl _,Nat.le_refl _,Nat.le_refl _,⟨[.claim cap r],rfl,(List.append_nil _).symm,
    newly_used first⟩⟩,.refl _⟩

theorem Segment.push (s : World) (v : Async.Value) :
    Segment s { s.log (.push v) with sequence := s.sequence ++ [v] } :=
  ⟨⟨.refl _,Nat.le_refl _,Nat.le_refl _,⟨[.push v],rfl,rfl,fun _ => rfl⟩⟩,.refl _⟩

end JsProof.Test262.PromiseMethod
