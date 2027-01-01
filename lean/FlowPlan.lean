/-!
An open operational semantics. Local steps and requests both thread the same
state. A request can invoke the interpreter again (a loop back edge, a call
or an accessor). The expansion is supplied once for the whole program.

A derivation is finite and has no fuel index. A policy adds obligations at
request boundaries. Erasing it cannot change the program's behaviour.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

inductive Plan (W Q R A : Type) where
  | done (a : A)
  | blocked (reason : String)
  | read (next : W → Plan W Q R A)
  | write (state : W) (next : Plan W Q R A)
  | request (q : Q) (next : R → Plan W Q R A)

variable {W Q R A B C : Type}

namespace Plan

def bind (x : Plan W Q R A) (k : A → Plan W Q R B) : Plan W Q R B :=
  match x with
  | .done a => k a
  | .blocked reason => .blocked reason
  | .read f => .read fun s => bind (f s) k
  | .write s y => .write s (bind y k)
  | .request q f => .request q fun r => bind (f r) k

def send (q : Q) : Plan W Q R R := .request q .done

def action (f : W → Option (A × W)) (reason : String) : Plan W Q R A :=
  .read fun s => match f s with
    | none => .blocked reason
    | some (a,t) => .write t (.done a)

end Plan

abbrev Expansion (W Q R : Type) := Q → Plan W Q R R

structure System (W Q R : Type) where
  expand : Expansion W Q R
  permit : Q → W → Prop := fun _ _ => True

def plain (e : Expansion W Q R) : System W Q R := ⟨e,fun _ _ => True⟩

def System.erase (m : System W Q R) : System W Q R := ⟨m.expand,fun _ _ => True⟩

/-- Every request needs a derivation for its expansion before its continuation
can run. In particular, recursive requests cannot justify themselves. -/
inductive Runs (m : System W Q R) : {A : Type} → Plan W Q R A → W → A → W → Prop where
  | done : Runs m (.done a) s a s
  | read : Runs m (f s) s a t → Runs m (.read f) s a t
  | write : Runs m x u a t → Runs m (.write u x) s a t
  | request : m.permit q s → Runs m (m.expand q) s r u → Runs m (f r) u a t →
      Runs m (.request q f) s a t

variable {m : System W Q R} {x : Plan W Q R A} {k : A → Plan W Q R B}
  {s t u : W} {a : A} {b : B} {q : Q} {r : R}

namespace Runs

theorem erase (h : Runs m x s a t) : Runs m.erase x s a t := by
  induction h with
  | done => exact .done
  | read _ ih => exact .read ih
  | write _ ih => exact .write ih
  | request _ _ _ left right => exact .request trivial left right

theorem done_iff : Runs m (.done a) s b' t ↔ a = b' ∧ s = t := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem read_iff {f : W → Plan W Q R A} :
    Runs m (.read f) s a t ↔ Runs m (f s) s a t := by
  exact ⟨fun h => by cases h; assumption, .read⟩

theorem write_iff : Runs m (.write u x) s a t ↔ Runs m x u a t := by
  exact ⟨fun h => by cases h; assumption, .write⟩

theorem request_iff {f : R → Plan W Q R A} :
    Runs m (.request q f) s a t ↔
      m.permit q s ∧ ∃ r u, Runs m (m.expand q) s r u ∧ Runs m (f r) u a t := by
  constructor
  · intro h
    cases h with
    | request ok start finish => exact ⟨ok,_,_,start,finish⟩
  · rintro ⟨ok,_,_,start,finish⟩; exact .request ok start finish

theorem send_iff : Runs m (.send q) s r t ↔ m.permit q s ∧ Runs m (m.expand q) s r t := by
  constructor
  · intro h
    obtain ⟨ok,_,_,body,finish⟩ := request_iff.mp h
    cases finish
    exact ⟨ok,body⟩
  · exact fun h => .request h.1 h.2 .done

theorem bind_iff : Runs m (x.bind k) s b t ↔
    ∃ a u, Runs m x s a u ∧ Runs m (k a) u b t := by
  induction x generalizing s with
  | done a =>
    rw [Plan.bind]
    constructor
    · exact fun h => ⟨a,s,.done,h⟩
    · rintro ⟨_,_,h,rest⟩; cases h; exact rest
  | blocked reason =>
    rw [Plan.bind]
    exact ⟨fun h => (by cases h),fun ⟨_,_,h,_⟩ => (by cases h)⟩
  | read f ih =>
    constructor
    · intro h
      obtain ⟨a,v,first,rest⟩ := (ih s).mp (read_iff.mp h)
      exact ⟨a,v,.read first,rest⟩
    · rintro ⟨a,v,first,rest⟩
      exact .read ((ih s).mpr ⟨a,v,read_iff.mp first,rest⟩)
  | write u y ih =>
    constructor
    · intro h
      obtain ⟨a,v,first,rest⟩ := ih.mp (write_iff.mp h)
      exact ⟨a,v,.write first,rest⟩
    · rintro ⟨a,v,first,rest⟩
      exact .write (ih.mpr ⟨a,v,write_iff.mp first,rest⟩)
  | request q f ih =>
    rw [Plan.bind,request_iff]
    constructor
    · rintro ⟨ok,r,u,head,rest⟩
      obtain ⟨a,v,left,right⟩ := (ih r).mp rest
      exact ⟨a,v,.request ok head left,right⟩
    · rintro ⟨a,v,first,last⟩
      obtain ⟨ok,r,u,head,rest⟩ := request_iff.mp first
      exact ⟨ok,r,u,head,(ih r).mpr ⟨a,v,rest,last⟩⟩

theorem bind (left : Runs m x s a u) (right : Runs m (k a) u b t) :
    Runs m (x.bind k) s b t := bind_iff.mpr ⟨_,_,left,right⟩

theorem action_iff {f : W → Option (A × W)} {why : String} :
    Runs m (.action f why) s a t ↔ f s = some (a,t) := by
  rw [Plan.action,read_iff]
  cases f s with
  | none => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | some pair =>
    obtain ⟨v,u⟩ := pair
    rw [write_iff,done_iff,Option.some.injEq,Prod.mk.injEq]

end Runs

abbrev Post (W A : Type) := A → W → Prop

def wp (m : System W Q R) (x : Plan W Q R A) (post : Post W A) (s : W) : Prop :=
  ∃ a t, Runs m x s a t ∧ post a t

def Triple (m : System W Q R) (pre : W → Prop) (x : Plan W Q R A) (post : Post W A) :=
  ∀ s, pre s → wp m x post s

variable {p : W → Prop} {post : Post W A} {goal : Post W B}

theorem wp.done : wp m (.done a) post s ↔ post a s := by
  constructor
  · rintro ⟨_,_,h,out⟩; cases h; exact out
  · exact fun h => ⟨_,_,.done,h⟩

theorem wp.blocked {why : String} : ¬ wp m (.blocked why) post s := by
  rintro ⟨_,_,h,_⟩; cases h

theorem wp.bind_iff : wp m (x.bind k) goal s ↔
    wp m x (fun a t => wp m (k a) goal t) s := by
  constructor
  · rintro ⟨b,t,run,last⟩
    obtain ⟨a,u,left,right⟩ := Runs.bind_iff.mp run
    exact ⟨a,u,left,b,t,right,last⟩
  · rintro ⟨a,u,left,b,t,right,last⟩
    exact ⟨b,t,left.bind right,last⟩

theorem wp.send_iff {finish : Post W R} :
    wp m (.send q) finish s ↔ m.permit q s ∧ wp m (m.expand q) finish s := by
  constructor
  · rintro ⟨r,t,run,out⟩
    obtain ⟨ok,body⟩ := Runs.send_iff.mp run
    exact ⟨ok,r,t,body,out⟩
  · rintro ⟨ok,r,t,run,out⟩
    exact ⟨r,t,Runs.send_iff.mpr ⟨ok,run⟩,out⟩

theorem wp.consequence {post' : Post W A} (h : wp m x post s)
    (next : ∀ a t, post a t → post' a t) : wp m x post' s := by
  obtain ⟨a,t,run,out⟩ := h
  exact ⟨a,t,run,next _ _ out⟩

theorem Triple.bind (left : Triple m p x post)
    (right : ∀ a, Triple m (post a) (k a) goal) : Triple m p (x.bind k) goal :=
  fun v ok => wp.bind_iff.mpr ((left v ok).consequence right)

theorem Triple.frame {i : W → Prop} (h : Triple m p x post)
    (stable : ∀ s a t, i s → Runs m x s a t → i t) :
    Triple m (fun s => p s ∧ i s) x (fun a t => post a t ∧ i t) := by
  rintro v ⟨pre,inv⟩
  obtain ⟨a,t,run,out⟩ := h v pre
  exact ⟨a,t,run,out,stable v a t inv run⟩

/-- Simultaneous total correctness for any family of requests, including
mutually recursive functions. The measure may depend on the initial state.
A recursive hypothesis is available only on a strictly smaller request. -/
theorem wp.recursion {pre : Q → W → Prop} {post : Q → W → Post W R}
    (rank : Q → W → Nat)
    (step : ∀ q s, pre q s →
      (∀ q' s', pre q' s' → rank q' s' < rank q s →
        wp m (.send q') (post q' s') s') →
      m.permit q s ∧ wp m (m.expand q) (post q s) s) :
    ∀ q s, pre q s → wp m (.send q) (post q s) s := by
  suffices ∀ n q s, rank q s < n → pre q s → wp m (.send q) (post q s) s from
    fun q s h => this _ q s (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => exact fun _ _ lt => False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    intro q s bound h
    apply wp.send_iff.mpr
    apply step q s h
    intro q' s' ok lt
    exact ih q' s' (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ bound)) ok

end JsProof.Flow
