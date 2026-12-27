import Test262AsyncTicksOrder

/-! Every completed job preserves the two projected traces and snapshot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncTicks
open Values (Text)
open Async (Outcome)

variable {p : Program} {s t : Cursor} {id fresh child : Nat} {r : Outcome}
  {label : Text} {done : Bool} {commands : List Op} {job : Job}

theorem tick_order (ok : Invariant p s) (h : tick p s label child = some (t,commands)) :
    Invariant p t := by
  unfold tick at h
  cases tail : s.remaining with
  | nil => rw [tail] at h; cases h
  | cons a xs =>
    rw [tail] at h
    obtain ⟨_,guarded,step⟩ := bind_some h
    have eq := guard_true guarded
    cases step
    subst a
    refine ⟨?_,?_,ok.seen.extend _⟩
    · change (s.trace ++ [Mark.tick label]).filterMap Mark.worker = s.phase.path p
      rw [List.filterMap_append,ok.order]
      exact List.append_nil _
    · change (s.trace ++ [Mark.tick label]).filterMap Mark.clock ++ xs = p.ticks
      have known := ok.clock
      rw [tail] at known
      rw [List.filterMap_append,List.append_assoc]
      exact known

theorem compare_order (ok : Invariant p s) (h : compare p s child = some (t,commands)) :
    Invariant p t := by
  unfold compare at h
  obtain ⟨_,guarded,h⟩ := bind_some h
  cases h
  refine ⟨ok.order,ok.clock,?_⟩
  have clock := ok.clock
  rw [(guard_true guarded).1,List.append_nil] at clock
  intro xs observed
  cases observed
  exact ⟨s.trace,[],(List.append_nil _).symm,rfl,clock⟩

theorem unwrap_order (ok : Invariant p s)
    (h : unwrap p s id done r = some (t,commands)) : Invariant p t := by
  unfold unwrap at h
  obtain ⟨_,phase,h⟩ := bind_some h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨_,wait,h⟩ := bind_some h
  cases h
  apply ok.record
  rw [guard_true phase]
  change (prior p done ++ lookups p.mode p.hook done) ++ [.unwrap done] =
    prior p done ++ segment p done
  rw [List.append_assoc,segment,extra,guard_true wait]
  rfl

theorem resume_order (ok : Invariant p s)
    (h : resume p s fresh id done r = some (t,commands)) : Invariant p t := by
  unfold resume at h
  cases failed : r.isRejection with
  | true =>
    rw [failed,ite_eq_left rfl] at h
    obtain ⟨_,phase,more⟩ := bind_some h
    obtain ⟨_,wait,step⟩ := bind_some more
    cases step
    apply ok.record
    rw [(guard_true phase).1]
    change (prior p false ++ lookups p.mode p.hook false) ++ [.rejected] =
      (prior p false ++ segment p false) ++ [.rejected]
    rw [segment,extra,guard_true wait,ite_eq_right (by intro h; cases h),List.append_nil]
  | false =>
    rw [failed,ite_eq_right (by intro h; cases h)] at h
    obtain ⟨_,phase,more⟩ := bind_some h
    have waiting := (guard_true phase).1
    cases done with
    | true =>
      cases more
      apply ok.record
      rw [waiting]
      rfl
    | false =>
      obtain ⟨packet,pulled,step⟩ := bind_some more
      cases step
      apply ok.record
      rw [waiting,packet_path pulled]
      change (prior p false ++ segment p false) ++ (.body :: packet.events) =
        ((prior p false ++ segment p false) ++ [.body]) ++ packet.events
      rw [List.append_assoc (prior p false ++ segment p false)]
      rfl

theorem recover_order (ok : Invariant p s)
    (h : recover p s child r = some (t,commands)) : Invariant p t := by
  unfold recover at h
  cases hook : p.hook with
  | inherited => rw [hook] at h; cases h
  | ownThrow =>
    rw [hook] at h
    obtain ⟨_,phase,h⟩ := bind_some h
    cases h
    apply ok.record
    rw [(guard_true phase).1,Phase.path,Phase.path,
      List.append_assoc (prior p false ++ segment p false)]
    rfl

end JsProof.Test262.AsyncTicks
