
import Test262AsyncClose

/- Postconditions across the actual queue. The synchronous prefix records
   both native protocol calls. A successful trace relates that concrete heap
   to its observed final heap and settled result. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncClose

theorem launched {p : Program} {s : World} (h : launch p = some s) :
    s.h = initial p (beforeBody {}) ∧ s.jobs = 0 ∧ s.result = none ∧
    s.tasks.queue = [(.body,.fulfilled (.object 4))] ∧
    s.tasks.lookup 0 = some (.pending [.inspect]) := by
  unfold launch at h
  rw [before_body] at h
  cases h
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem pending_subscription (p : Program) (prior : Exit) (s : World) (w : Bool)
    (pending : p.property = .method w .pending) :
    ∃ t, s.suspend p prior (.object 12) = some t ∧
      t.tasks.queue = s.tasks.queue ∧ t.h = s.h ∧ t.result = s.result ∧
      t.host.reports = s.host.reports ∧
      t.tasks.lookup s.tasks.fresh = some (.pending [.resume prior]) := by
  unfold World.suspend
  rw [pending]
  change ∃ t, (s.tasks.alloc.subscribe s.tasks.fresh (.resume prior) >>=
    fun tasks => some { s with tasks }) = some t ∧ _
  rw [Async.State.subscribe_pending s.tasks.allocated]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,s.tasks.alloc.put_here _ _⟩

theorem settled_subscription (p : Program) (prior : Exit) (s : World) (w : Bool)
    (resolved : p.property = .method w .object) :
    ∃ t, s.suspend p prior (.object 11) = some t ∧
      t.tasks.queue = s.tasks.queue ++ [(.resume prior,.fulfilled (.object 11))] ∧
      t.h = s.h ∧ t.result = s.result ∧ t.host.reports = s.host.reports := by
  unfold World.suspend
  rw [resolved]
  let id := s.tasks.fresh
  let r := Async.Outcome.fulfilled (.object 11)
  let u := s.tasks.alloc.notify id [] r
  change ∃ t, (s.tasks.alloc.settle id r >>= fun v =>
    (v.subscribe id (.resume prior) >>= fun tasks => some { s with tasks })) = some t ∧ _
  rw [Async.State.settle_pending s.tasks.allocated r rfl]
  change ∃ t, (u.subscribe id (.resume prior) >>= fun tasks => some { s with tasks }) =
    some t ∧ _
  have ready : u.lookup id = some (.settled r) := s.tasks.alloc.put_here _ _
  rw [Async.State.subscribe_settled ready]
  refine ⟨_,rfl,?_,rfl,rfl,rfl⟩
  change (s.tasks.queue ++ []) ++ _ = _
  rw [List.append_nil]

theorem Post.no_pending {p : Program} {s : World} (post : Post p s) (w : Bool) :
    p.property ≠ .method w .pending := by
  intro pending
  obtain ⟨x,_,_,expectedResult,_⟩ := post.2
  rw [pending,pending_waits] at expectedResult
  cases expectedResult

theorem Post.throw_preserved {p : Program} {s : World} {msg : Values.Text}
    (post : Post p s) (body : p.body = .raise msg) :
    s.result = some (.throwValue (.object 9)) ∧
    s.outcome = some (.rejected (.testError 9)) := by
  obtain ⟨x,r,finished,want,encoded,observed,_⟩ := post.2
  rw [body] at want
  rcases thrown_wins msg p.property with pending|wins
  · rw [pending] at want; cases want
  · rw [wins] at want; cases want; cases encoded; exact ⟨finished,observed⟩

def Frame (p : Program) (first last : World) : Prop :=
  first.h.nodes = last.h.nodes ∧ first.h.extra = beforeBody {} ∧
  last.h.extra = after p.property {} ∧
  last.h.extra.iterations = first.h.extra.iterations + 1 ∧
  last.h.extra.writes = first.h.extra.writes + (if p.property.writes then 1 else 0) ∧
  first.result = none ∧ first.tasks.lookup 0 = some (.pending [.inspect]) ∧
  ∃ r, last.outcome = some r ∧ p.expected.matches r = true

theorem frame {p : Program} {first last : World}
    (start : launch p = some first) (post : Post p last) : Frame p first last := by
  obtain ⟨heap,_,waiting,_,subscribed⟩ := launched start
  obtain ⟨nodes,it,writes,_⟩ := post.effects
  obtain ⟨_,r,_,_,_,committed,want⟩ := post.2
  refine ⟨?_,?_,?_,?_,?_,waiting,subscribed,r,committed,want⟩
  · rw [heap,nodes]; rfl
  · rw [heap]; rfl
  · rw [post.1]; rfl
  · rw [heap,it]; rfl
  · rw [heap,writes]
    exact (Nat.zero_add _).symm

theorem Program.postcondition {p : Program} (ok : p.Passes) :
    ∃ first history last, launch p = some first ∧
      Reactions.Runs (engine p) first history last ∧ Frame p first last ∧
      last.tasks.unhandled = [] ∧ last.host.reports.length = 1 ∧
      ∀ n, (∃ t, p.run n = some t) ↔ history.length ≤ n := by
  obtain ⟨first,history,last,start,run,host,post⟩ := ok
  refine ⟨first,history,last,start,run,frame start post,host.2.2.1,host.one_done,?_⟩
  intro n
  unfold Program.run
  rw [start]
  exact run.budget n

theorem Program.pending_impossible {p : Program} {write : Bool}
    (pending : p.property = .method write .pending) : ¬ p.Passes := by
  rintro ⟨_,_,_,_,_,_,post⟩
  exact post.no_pending write pending

theorem Program.same_effects {a b : Program} {s t : World}
    (first : Post a s) (second : Post b t) (shared : a.property = b.property) :
    s.h.extra = t.h.extra := by
  rw [first.1,second.1]
  change after a.property {} = after b.property {}
  rw [shared]

end JsProof.Test262.AsyncClose
