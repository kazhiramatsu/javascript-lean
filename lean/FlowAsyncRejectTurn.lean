import FlowAsyncDelegateDrain
import Test262AsyncReject

/-! A one-turn entry to the delegate scheduler lets a caller pause
    after any prefix, without assuming quiescence there. The caller
    supplies a handler, the queue supplies the actual reaction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRejectComposition
open AsyncDelegate (Frame Client Machine Step Store Turn Moves)
open AsyncReject (Link Listener reason retry)
open AsyncDelegateComposition (World System Code expansion)
open Flow (Runs)

open AsyncDelegateComposition (turns pop job job_iff turn_iff)
variable {sys : System} {s t : Machine} {h : Store} {w : World} {x : Step}
  {xs ys : List Step}

def check {A : Type} (test : Prop) [Decidable test] (next : Code A) : Code A :=
  if test then next else .blocked "invalid generator reaction"

theorem check_iff {A : Type} {a : A} {v : World} {test : Prop} [Decidable test] {k : Code A} :
    Runs sys (check test k) v a w ↔ test ∧ Runs sys k v a w := by
  unfold check
  split
  next ok => exact ⟨fun run => ⟨ok,run⟩,And.right⟩
  next bad => exact ⟨fun run => (by cases run), fun h => False.elim (bad h.1)⟩

def peek {A : Type} (expected : Turn) (k : Code A) : Code A :=
  .read fun v =>
    match turns v.machine with
    | [] => .blocked "missing reaction"
    | t::_ => check (t = expected) k

theorem peek_iff {A : Type} {a : A} {v : World} {expected : Turn} {k : Code A} :
    Runs sys (peek expected k) v a w ↔
      (∃ tail, turns v.machine = expected :: tail) ∧ Runs sys k v a w := by
  rw [peek,Runs.read_iff]
  cases turns v.machine with
  | nil =>
    constructor
    · intro bad; cases bad
    · rintro ⟨⟨_,bad⟩,_⟩; cases bad
  | cons first tail =>
    rw [check_iff]
    exact ⟨fun ⟨eq,h⟩ => ⟨⟨_,by rw [eq]⟩,h⟩,fun ⟨⟨_,eq⟩,h⟩ => ⟨(List.cons.inj eq).1,h⟩⟩

def tick (x : Step) : Code Unit :=
  peek x.turn <| .read fun v =>
    .write ⟨v.heap,⟨none,pop v.machine⟩,[x]⟩ (job x.turn)

theorem tick_iff :
    Runs sys (tick x) ⟨h,s,[]⟩ () w ↔ ∃ u, Moves s x u ∧ w = ⟨h,u,[]⟩ := by
  rw [tick,peek_iff,Runs.read_iff,Runs.write_iff,job_iff]
  exact turn_iff

theorem append_runs : AsyncDelegate.Runs s (xs ++ ys) t ↔
    ∃ mid, AsyncDelegate.Runs s xs mid ∧ AsyncDelegate.Runs mid ys t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro run; exact ⟨s,.idle,run⟩
    · rintro ⟨_,first,tail⟩
      cases first
      exact tail
  | cons x xs ih =>
    constructor
    · intro all
      cases all with
      | next one tail =>
        obtain ⟨u,pre,post⟩ := ih.mp tail
        exact ⟨u,.next one pre,post⟩
    · rintro ⟨_,part,tail⟩
      cases part with
      | next one more => exact .next one (ih.mpr ⟨_,more,tail⟩)

theorem segment_iff : Runs sys (Flow.Series.compile tick xs) ⟨h,s,[]⟩ () w ↔
    ∃ u, AsyncDelegate.Runs s xs u ∧ w = ⟨h,u,[]⟩ := by
  induction xs generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    constructor
    · exact fun eq => ⟨_,.idle,eq.symm⟩
    · rintro ⟨_,empty,rfl⟩; cases empty; rfl
  | cons step more ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩
      obtain ⟨_,one,rfl⟩ := tick_iff.mp head
      obtain ⟨_,rest,eq⟩ := ih.mp tail
      exact ⟨_,.next one rest,eq⟩
    · rintro ⟨t,run,rfl⟩
      cases run with
      | next one tail => exact ⟨_,tick_iff.mpr ⟨_,one,rfl⟩,ih.mpr ⟨_,tail,rfl⟩⟩

theorem append :
    Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile tick (xs ++ ys)) ⟨h,s,[]⟩)
      (Flow.VM.start (.done ()) w) ↔
    ∃ mid, Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile tick xs) ⟨h,s,[]⟩)
        (Flow.VM.start (.done ()) mid) ∧
      Flow.VM.Trace expansion (Flow.VM.start (Flow.Series.compile tick ys) mid)
        (Flow.VM.start (.done ()) w) := Flow.Series.trace_append

end JsProof.Test262.AsyncRejectComposition
