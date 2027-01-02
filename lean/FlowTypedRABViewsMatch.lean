import FlowTypedRABViewsObserve

/-! A complete byte-level run with no resize in its loop determines every
logical pull. Preserve the observed values and the exact terminal index. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeViews
open IteratorResize
open Objects.Iteration
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (machine Code isolate require)
open Flow (Runs)
variable {k : IteratorResize.Kind} {r : Region} {p : IteratorResize.Plan}
  {e : Element} {le : Bool} {s u : IteratorResize.State} {b c : Block}
  {w : Level} {out : Answer} {x y : Row} {z : Final}

theorem exhausted_at (image : Image e le s.memory b)
    (cursor : w = here w.heap p.kind s.index)
    (done : request p.region e le b w = some (.normal (Indexed.finish layout (Indexed.stopped w)))) :
    pull s.memory p.region s.index p.kind = .done := by
  rw [cursor] at done
  cases step : pull s.memory p.region s.index p.kind with
  | typeError => rw [rejected image step w.heap] at done; cases done
  | done => rfl
  | yield =>
    obtain ⟨_,act⟩ := yielded image step w.heap
    exact False.elim (stillLive act done)

theorem advanced_at (image : Image e le s.memory b)
    (cursor : w = here w.heap p.kind s.index) (a : Produced p.region e le b w x out) :
    ∃ y, pull s.memory p.region s.index p.kind = .yield y ∧ observe x = observe y := by
  rw [cursor] at a
  cases step : pull s.memory p.region s.index p.kind with
  | typeError =>
    have eq := a.step
    rw [rejected image step w.heap] at eq
    cases eq
  | done => exact False.elim (stillLive a (exhausted image step w.heap))
  | yield =>
    obtain ⟨_,act⟩ := yielded image step w.heap
    exact ⟨_,rfl,recorded a act⟩

theorem index {t : IteratorResize.State} (eq : t.rev.map observe = u.rev.map observe) :
    t.index = u.index := by
  have count := congrArg List.length eq
  rw [List.length_map,List.length_map] at count
  exact count

theorem projects (fixed : p.change = none) (image : Image e le s.memory b)
    (tr : IteratorResize.Trace e le p s b w z c) (done : z.1 = .complete)
    (mem : s.memory = u.memory) (rev : s.rev.map observe = u.rev.map observe) :
    ∃ n t, z.2.index = s.index + n ∧
      collect p (n+1) u = some (.complete,t) ∧ z.2.rev.map observe = t.rev.map observe := by
  induction tr generalizing u with
  | failed => cases done
  | ended cursor last =>
    have eq := exhausted_at image cursor last
    rw [mem,index rev] at eq
    exact ⟨0,u,rfl,by rw [collect,eq],rev⟩
  | @next w b x out t d z last s cursor read move _ ih =>
    obtain ⟨y,step,same⟩ := advanced_at image cursor read
    rw [mem,index rev] at step
    cases move with
    | change due _ => rw [State.due,fixed] at due; cases due
    | keep =>
      have next : (s.push x).rev.map observe = (u.push y).rev.map observe :=
        by
          change observe x :: s.rev.map observe = observe y :: u.rev.map observe
          rw [same,rev]
      obtain ⟨n,t,endAt,ran,eq⟩ := ih (u:=u.push y) image done mem next
      refine ⟨n+1,t,?_,?_,eq⟩
      · change z.2.index = s.index + 1 + n at endAt
        rw [endAt,Nat.add_assoc,Nat.add_comm 1 n]
      · rw [collect,step]
        have unchanged : update (u.push y) p = some (u.push y) := by
          rw [update,State.due,fixed];rfl
        dsimp only
        rw [unchanged]
        exact ran

end JsProof.Test262.ResizeViews
