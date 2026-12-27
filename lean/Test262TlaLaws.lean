import Test262TlaDelivery

/-!
Observable laws for the executable semantics. A normal chain of n awaits
requires exactly n actual reaction deliveries even for an already fulfilled
operand. The first rejection leaves no outer awaits to execute.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait
open Objects

-- Suspension is observably distinct from running the handler.
theorem parked {c k input stop} (ok : suspend c k input = some stop) :
    stop.reverse = c.reverse := by
  unfold suspend at ok
  obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  rfl

theorem reaction {c k input r last} (ok : wait c k input = some (r,last)) :
    ∃ stop, suspend c k input = some stop ∧ Delivered stop k r last ∧
      last.reverse = (k,r)::c.reverse := by
  obtain ⟨stop,hs,h⟩ := Assign.bind_some_iff.mp ok
  have d := resumed h
  exact ⟨stop,hs,d,d.recorded.trans (congrArg (List.cons (k,r)) (parked hs))⟩

inductive Resumes : Clock → V → Nat → Outcome → Clock → Prop where
  | zero (c v) : Resumes c v 0 (.fulfilled v) c
  | next {c v n u stop after r last}
      (park : suspend c .expression v = some stop)
      (dispatch : Delivered stop .expression (.fulfilled u) after)
      (rest : Resumes after u n r last) : Resumes c v (n+1) r last
  | fail {c v n e stop after}
      (park : suspend c .expression v = some stop)
      (dispatch : Delivered stop .expression (.rejected e) after) :
      Resumes c v (n+1) (.rejected e) after

theorem resumes {c v n r last} (ok : nested c v n = some (r,last)) :
    Resumes c v n r last := by
  induction n generalizing c v with
  | zero =>
    rw [nested] at ok
    cases ok
    exact .zero ..
  | succ n ih =>
    rw [nested] at ok
    obtain ⟨⟨result,after⟩,first,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨stop,hs,done,_⟩ := reaction first
    cases result with
    | fulfilled u => exact .next hs done (ih more)
    | rejected reason =>
      change some (Async.Outcome.rejected reason,after) = some (r,last) at more
      cases more
      exact .fail hs done

theorem Resumes.exact_count {c v n out last}
    (steps : Resumes c v n (.fulfilled out) last) :
    last.reverse.length = c.reverse.length + n := by
  induction n generalizing c v with
  | zero =>
    cases steps
    rfl
  | succ n ih =>
    cases steps with
    | next park dispatch rest =>
      rw [ih rest,dispatch.recorded,parked park,List.length_cons,Nat.succ_add,Nat.add_succ]

theorem awaited {w e r last} (ok : evaluate w e = some (r,last)) :
    ∃ input s, operand w e.operand = some (input,s) ∧
      Resumes s.clock input e.depth r last.clock ∧ last.env = s.env := by
  unfold evaluate at ok
  obtain ⟨⟨input,s⟩,read,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨out,c⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨input,s,read,resumes ran,rfl⟩

theorem throw_stops {a b w reason after} (raised : run a w = some (.rejected reason,after)) :
    run (.seq a b) w = some (.rejected reason,after) := by
  rw [run,raised]
  rfl

theorem branch_chosen {w test v after} (ok : evaluate w test = some (.fulfilled v,after))
    (yes no : World → Answer) :
    branch w test yes no = if v.truth then yes after else no after := by
  unfold branch
  rw [ok]
  rfl

theorem finally_keeps (r : Outcome) (v : V) : finishFinally r (.fulfilled v) = r := rfl
theorem finally_overrides (r : Outcome) (e : V) :
    finishFinally r (.rejected e) = .rejected e := rfl

theorem never_update (init body : Code) (x : Option String) (e : Expr) (a b : Option Expr)
    (w : World) :
    run (.loop init x e a body) w = run (.loop init x e b body) w := by
  rw [run,run]

theorem first_key (w : World) (v : V) :
    first w v .keys = some (.fulfilled (.scalar (.text [48])),w) := rfl
theorem first_value (w : World) (v : V) :
    first w v .values = some (.fulfilled v,w) := rfl

theorem tdz (w : World) (x : String) :
    lookup x (w.enter x none).env = none := by
  unfold World.enter
  rw [lookup,ite_eq_left rfl]

theorem restored (w : World) (x : String) (v : Option V) :
    (w.enter x v).exit = some w := rfl

end JsProof.Test262.ModuleAwait
