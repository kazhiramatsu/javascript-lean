import Test262AsyncHeadMachine

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncHead
open AsyncEdge (bind_some guard_true)
open Async (Outcome)

inductive Event where
  | unwrap (item : Option Nat)
  | resume (item : Option Nat)
  | compare
  | done
  deriving DecidableEq

def mark : Job → Event
  | (.unwrap _ v,_) => .unwrap v
  | (.resume _ v,_) => .resume v
  | (.inspect,_) => .compare
  | (.notify,_) => .done

def pair (v : Nat) : List Event := [.unwrap (some v),.resume (some v)]

def path (s : Cursor) : List Event :=
  let more : List Event := match s.phase with
    | .wrapping _ => []
    | .resuming _ => [.unwrap s.todo.head?]
    | .checking => [.unwrap none,.resume none]
    | .notifying _ => [.unwrap none,.resume none,.compare]
    | .reported _ => [.unwrap none,.resume none,.compare,.done]
  s.written.flatMap pair ++ more

def Ended (p : Program) (s : Cursor) : Prop :=
  match s.phase with
  | .wrapping _ | .resuming _ => True
  | .checking => s.todo = []
  | .notifying r => s.todo = [] ∧ r = assertion p s.slot
  | .reported v => s.todo = [] ∧ v = payload (assertion p s.slot)

structure Invariant (p : Program) (s : Cursor) : Prop where
  split : p.values = s.written ++ s.todo
  slot : s.slot = s.written.getLast?
  ended : Ended p s

def Step (p : Program) (s t : Cursor) (e : Event) : Prop :=
  Invariant p s → Invariant p t ∧ path t = path s ++ [e]

variable {p : Program} {s t : Cursor} {fresh id : Nat} {item : Option Nat}
  {r : Outcome} {ops : List (AsyncEdge.Op Tag)}

theorem started (h : launch p = some (s,ops)) : Invariant p s ∧ path s = [] := by
  cases h
  exact ⟨⟨rfl,rfl,True.intro⟩,rfl⟩

theorem unwrapped (h : unwrap s id item r = some (t,ops)) : Step p s t (.unwrap item) := by
  unfold unwrap at h
  obtain ⟨_,guarded,step⟩ := bind_some h
  obtain ⟨before,eq,_⟩ := guard_true guarded
  cases step
  intro inv
  refine ⟨⟨inv.split,inv.slot,True.intro⟩,?_⟩
  unfold path
  rw [before,eq]
  exact (congrArg (fun xs => xs ++ [Event.unwrap s.todo.head?])
    (List.append_nil (s.written.flatMap pair))).symm

theorem last_written (vs : List Nat) (v : Nat) :
    (vs ++ [v]).getLast? = some v := by
  induction vs with
  | nil => rfl
  | cons n ns ih =>
    cases ns with
    | nil => rfl
    | cons a tail =>
      change (n :: a :: (tail ++ [v])).getLast? = some v
      rw [List.getLast?_cons_cons]
      exact ih

theorem resumed (h : resume fresh s id item r = some (t,ops)) :
    Step p s t (.resume item) := by
  unfold resume at h
  obtain ⟨_,guarded,step⟩ := bind_some h
  obtain ⟨before,eq,_⟩ := guard_true guarded
  intro inv
  cases suffix : s.todo with
  | nil =>
    rw [suffix] at step
    cases step
    have eqn := inv.split
    rw [suffix] at eqn
    refine ⟨⟨eqn,inv.slot,rfl⟩,?_⟩
    unfold path
    rw [before,eq,suffix]
    exact (List.append_assoc (s.written.flatMap pair) [Event.unwrap none] [Event.resume none]).symm
  | cons n ns =>
    rw [suffix] at step
    cases step
    refine ⟨⟨?_,?_,True.intro⟩,?_⟩
    · change p.values = (s.written ++ [n]) ++ ns
      rw [inv.split,suffix,List.append_assoc]
      rfl
    · exact (last_written _ _).symm
    · unfold path
      rw [before,eq,suffix]
      change (s.written ++ [n]).flatMap pair ++ [] =
        (s.written.flatMap pair ++ [Event.unwrap (some n)]) ++ [Event.resume (some n)]
      rw [List.append_nil,List.flatMap_append,List.append_assoc]
      rfl

theorem inspected (h : inspect p s r = some (t,ops)) : Step p s t .compare := by
  unfold inspect at h
  obtain ⟨_,guarded,step⟩ := bind_some h
  have before := (guard_true guarded).1
  cases step
  intro inv
  have ending := inv.ended
  rw [Ended,before] at ending
  refine ⟨⟨inv.split,inv.slot,⟨ending,rfl⟩⟩,?_⟩
  unfold path
  rw [before]
  exact (List.append_assoc (s.written.flatMap pair)
    [Event.unwrap none,.resume none] [Event.compare]).symm

theorem notified (h : notify s r = some (t,ops)) : Step p s t .done := by
  unfold notify at h
  obtain ⟨_,guarded,step⟩ := bind_some h
  have before := guard_true guarded
  cases step
  intro inv
  have ending := inv.ended
  rw [Ended,before] at ending
  refine ⟨⟨inv.split,inv.slot,⟨ending.1,congrArg payload ending.2⟩⟩,?_⟩
  unfold path
  rw [before]
  exact (List.append_assoc (s.written.flatMap pair)
    [Event.unwrap none,.resume none,.compare] [Event.done]).symm

theorem advanced {j : Job} (h : dispatch p fresh s j = some (t,ops)) : Step p s t (mark j) := by
  obtain ⟨tag,r⟩ := j
  cases tag <;> dsimp only [dispatch] at h
  · exact unwrapped h
  · exact resumed h
  · exact inspected h
  · exact notified h

end JsProof.Test262.AsyncHead
