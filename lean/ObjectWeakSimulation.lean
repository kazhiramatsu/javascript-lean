import ObjectWeakActions

/-!
The concrete job uses ordinary operations. A second execution may
insert arbitrary collection steps between them. Equality is required
for each method reply, kept list, brand, callback, held value and
unregister token. Registry targets are deliberately excluded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Weak
open Values

open Keyed (Registered)

def Related (a b : Reply × Memory) : Prop := a.1 = b.1 ∧ Link a.2 b.2

variable {s t u : Memory} {i f : ObjectId} {reg : Registered} {xs ys : List Cell}
  {v target held token : Value}

theorem register_link (rel : Link s t) (eq : xs.map Cell.visible = ys.map Cell.visible) :
    Related (register reg s i f xs target held token) (register reg t i f ys target held token) := by
  rw [register,register]
  split
  · refine ⟨rfl,rel.write i (.registry ?_)⟩
    rw [List.map_append,List.map_append,eq]
  · exact ⟨rfl,rel⟩

theorem unregister_link (rel : Link s t) (eq : xs.map Cell.visible = ys.map Cell.visible) :
    Related (unregister reg s i f xs token) (unregister reg t i f ys token) := by
  rw [unregister,unregister]
  split
  · obtain ⟨answer,left⟩ := visible_prune token eq
    refine ⟨?_,rel.write i (.registry left)⟩
    dsimp only
    rw [answer]
  · exact ⟨rfl,rel⟩

theorem dispatch_link {a b} (rel : Link s t) (same : Agree s.kept a b)
    (m : Method) (args : List Value) :
    Related (dispatch reg s i args m a) (dispatch reg t i args m b) := by
  cases same with
  | empty | absent => cases m <;> exact ⟨rfl,rel⟩
  | retained live =>
    cases m with
    | deref => exact ⟨rfl,rel.keep _⟩
    | _ => exact ⟨rfl,rel⟩
  | registry eq =>
    cases m with
    | deref => exact ⟨rfl,rel⟩
    | register => exact register_link rel eq
    | unregister => exact unregister_link rel eq

theorem simulate (rel : Link s t) (a : Action) : Related (run s a) (run t a) := by
  cases a with
  | pure => exact ⟨rfl,rel⟩
  | installRef i target =>
    exact ⟨rfl,(rel.keep target).write i (.retained (List.mem_append_right _ (.head [])))⟩
  | installRegistry i _ => exact ⟨rfl,rel.write i (.registry rfl)⟩
  | call _ m v args =>
    cases v with
    | object i => exact dispatch_link rel (rel.slots i) m args
    | _ => exact ⟨rfl,rel⟩

theorem simulate_after (rel : Link s t) (gc : Collections t u) (a : Action) :
    Related (run s a) (run u a) := simulate (rel.collections gc) a

structure Frame where
  action : Action
  accepts : Reply → Bool

def replies (s : Memory) : List Frame → List Reply
  | [] => []
  | x::xs =>
    let step := run s x.action
    step.1 :: replies step.2 xs

def check (s : Memory) : List Frame → Bool
  | [] => true
  | x::xs =>
    let step := run s x.action
    x.accepts step.1 && check step.2 xs

inductive Replay : Memory → List Frame → List Reply → Prop
  | done {s : Memory} : Replay s [] []
  | more {s t : Memory} {x : Frame} {xs answers} : Collections s t →
      Replay (run t x.action).2 xs answers →
      Replay s (x::xs) ((run t x.action).1::answers)

inductive Accepted : List Frame → List Reply → Prop
  | done : Accepted [] []
  | more {x : Frame} {xs answer answers} :
      x.accepts answer = true → Accepted xs answers → Accepted (x::xs) (answer::answers)

variable {fs : List Frame} {rs : List Reply}

theorem replay_exists (s : Memory) (fs : List Frame) : Replay s fs (replies s fs) := by
  induction fs generalizing s with
  | nil => exact .done
  | cons _ _ ih => exact .more .none (ih _)

theorem replies_stable (rel : Link s t) (exec : Replay t fs rs) : replies s fs = rs := by
  induction exec generalizing s with
  | done => rfl
  | @more _ _ x _ _ gc _ ih =>
    obtain ⟨same,next⟩ := simulate_after rel gc x.action
    rw [replies]
    dsimp only
    rw [same,ih next]

theorem check_iff (s : Memory) (fs : List Frame) :
    check s fs = true ↔ Accepted fs (replies s fs) := by
  induction fs generalizing s with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons x xs ih =>
    rw [check,replies]
    dsimp only
    rw [Bool.and_eq_true,ih]
    constructor
    · rintro ⟨head,tail⟩
      exact .more head tail
    · intro ok
      cases ok with
      | more a b => exact ⟨a,b⟩

def Guaranteed (fs : List Frame) := ∀ rs, Replay {} fs rs → Accepted fs rs

theorem guaranteed_iff : check {} fs = true ↔ Guaranteed fs := by
  rw [check_iff]
  constructor
  · intro accepted rs actual
    rw [← replies_stable linked_initial actual]
    exact accepted
  · intro all
    exact all _ (replay_exists _ _)

end JsProof.Objects.Weak
