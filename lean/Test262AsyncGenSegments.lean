import Test262AsyncGenDelta

/-! Effects of scheduling, yielding, closing and replying. The proof for
    draining requests allows any finite list of waiting generator clients.
    Its first request may observe an exception while later ones see done. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen
open Async (bind_some)
variable {s t : World} {id : Nat} {reason : Option Fault}

theorem Segment.wrap (s : World) (x : Option Item) :
    ∃ v u, s.wrap x = (v,u) ∧ s.remaining = u.remaining ∧ Segment 0 s u := by
  cases x with
  | none => exact ⟨_,_,rfl,rfl,refl _⟩
  | some item =>
    cases item with
    | scalar d => exact ⟨_,_,rfl,rfl,refl _⟩
    | _ => exact ⟨_,_,rfl,rfl,newObject _⟩

theorem settle_object {r : Async.Outcome} (h : s.settle id r = some t) :
    t.nextObject = s.nextObject := by
  unfold World.settle at h
  obtain ⟨_,_,h⟩ := bind_some h
  cases h
  rfl

theorem Segment.adapterPull {via : Option Nat} (h : s.adapterPull via = some t) :
    Segment 1 s t := by
  unfold World.adapterPull at h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨v,u,eq,rem,seg⟩ := wrap s s.remaining.head?
  dsimp only at h
  rw [eq,rem] at h
  let b := { (u.push (.pull u.remaining.head?.isNone)) with remaining := u.remaining.tail }
  obtain ⟨a,ready,h⟩ := bind_some h
  obtain ⟨w,sub,h⟩ := bind_some h
  have obj : a.nextObject = b.nextObject := settle_object (s := b.alloc.alloc) ready
  have first : Segment 1 s b := seg.thenPull (pulled u)
  have second := ((first.trans (alloc b)).trans (alloc b.alloc)).trans (settle ready)
  have next : Segment 0 a { a with nextObject := b.nextObject+1 } := by
    rw [← obj]
    exact newObject _
  exact ((second.trans next).trans (subscribe sub)).trans (subscribe h)

theorem Segment.pull (h : s.pull = some t) : Segment 1 s t := by
  unfold World.pull at h
  cases mode : s.stream <;> rw [mode] at h
  · exact adapterPull h
  · obtain ⟨_,a,h⟩ := bind_some h
    have start := (alloc s).trans (push s.alloc .delegateNext rfl rfl)
    have pulledOnce := adapterPull a
    exact (start.thenPull pulledOnce).trans (subscribe h)
  · cases h
  · obtain ⟨_,a,h⟩ := bind_some h
    have start := (alloc s).trans (push s.alloc .delegateNext rfl rfl)
    have pulledOnce := adapterPull a
    exact (start.thenPull pulledOnce).trans (subscribe h)
  · cases h
  · cases h
  · cases h

theorem Segment.publish {r : IteratorResult} (h : s.publish id r = some t) :
    Segment 0 s t := by
  unfold World.publish at h
  obtain ⟨_,_,h⟩ := bind_some h
  let u := s.push (.publish r.done)
  have task := settle h
  exact ((push s (.publish r.done) rfl rfl).trans (iterResult u r.value r.done)).trans task

theorem Segment.closeArray (h : s.closeArray reason = some t) : Segment 0 s t := by
  unfold World.closeArray at h
  obtain ⟨_,done,h⟩ := bind_some h
  let u := s.push (.close reason)
  let v := u.iterResult Async.undef true
  have result := (push s (.close reason) rfl rfl).trans (iterResult u Async.undef true)
  have task := settle done
  exact ((result.trans (alloc v)).trans task).trans (subscribe h)

theorem Segment.closeDelegate (h : s.closeDelegate reason = some t) : Segment 0 s t := by
  unfold World.closeDelegate at h
  obtain ⟨_,done,h⟩ := bind_some h
  obtain ⟨_,sub,h⟩ := bind_some h
  let u := s.push (.close reason)
  have started := ((push s (.close reason) rfl rfl).trans (alloc u)).trans (alloc u.alloc)
  have task := settle done
  exact ((started.trans task).trans (subscribe sub)).trans (subscribe h)

theorem Segment.close (h : s.close reason = some t) : Segment 0 s t := by
  unfold World.close at h
  cases mode : s.stream <;> rw [mode] at h
  · exact closeArray h
  · cases h
  · cases h
  · exact closeDelegate h
  · cases h
  · cases h
  · cases h

theorem Segment.returnValue (h : s.returnValue id = some t) : Segment 0 s t := by
  unfold World.returnValue at h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨_,done,h⟩ := bind_some h
  let u := s.push .returnValue
  have result := (push s .returnValue rfl rfl).trans (iterResult u Async.undef true)
  have task := settle done
  exact ((result.trans (alloc (u.iterResult Async.undef true))).trans task).trans
    (subscribe h)

theorem Segment.adapterClosed (h : s.adapterClosed id = some t) : Segment 0 s t := by
  unfold World.adapterClosed at h
  obtain ⟨_,_,h⟩ := bind_some h
  have result := (push s .adapterClosed rfl rfl).trans
    (iterResult (s.push .adapterClosed) Async.undef true)
  have task := settle h
  exact result.trans task

theorem Segment.reply {form : Form} (h : s.reply form id reason = some t) :
    Segment 0 s t := by
  cases reason with
  | some e =>
    rw [World.reply] at h
    exact (push s (.reply id (some e)) rfl rfl).trans (reject h)
  | none =>
    have logged := push s (.reply id none) rfl rfl
    cases form with
    | function => rw [World.reply] at h; exact logged.trans (settle h)
    | generator =>
      rw [World.reply] at h
      exact (logged.trans (iterResult (s.push (.reply id none)) Async.undef true)).trans (settle h)

theorem Segment.drainRequests {reqs : List Nat} (h : s.drainRequests reqs = some t) :
    Segment 0 s t := by
  induction reqs generalizing s with
  | nil => rw [World.drainRequests] at h; cases h; exact refl s
  | cons id ids ih =>
    rw [World.drainRequests] at h
    obtain ⟨_,result,h⟩ := bind_some h
    exact (reply result).trans (ih h)

theorem Segment.finish {form : Form} (h : s.finish form reason = some t) :
    Segment 0 s t := by
  unfold World.finish at h
  cases q : s.requests with
  | nil => rw [q] at h; cases h
  | cons j js =>
    rw [q] at h
    obtain ⟨_,_,h⟩ := bind_some h
    obtain ⟨_,result,h⟩ := bind_some h
    exact (reply result).trans (drainRequests h)

theorem Segment.firstRequest {form : Form} (state : s.phase = .suspendedStart)
    (h : request form s = some t) : Segment 1 s t := by
  unfold request at h
  rw [state] at h
  let event := if form == .generator then Event.request s.tasks.fresh else .beginCall
  have silent : pulls [event] = 0 ∧ fetched [event] = 0 := by
    cases form <;> exact ⟨rfl,rfl⟩
  have initial := pull h
  exact ((alloc s).trans (push s.alloc event silent.1 silent.2)).thenPull initial

theorem Segment.fromLaunch {p : Program} (h : launch p = some t) : Segment 1 (fresh p) t := by
  unfold launch at h
  obtain ⟨u,begin,h⟩ := bind_some h
  obtain ⟨v,done,h⟩ := bind_some h
  have started := (firstRequest rfl begin).trans (alloc u)
  exact ((started.trans (subscribe done)).trans (alloc v)).trans (subscribe h)

end JsProof.Test262.AsyncGen
