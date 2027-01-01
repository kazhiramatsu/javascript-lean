import FlowTemporalMoveWitness

/-!
Synchronize every VM statement with its concrete Script transition.
The list of still-pending declarations is explicit. Splitting a prefix
cannot silently discard bindings owned by a later suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMoveComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Expected Calendars)
open TemporalBoundary (Host Live Start)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove TemporalPlans
open Flow (Runs)


variable {S : Type} {r : Host} {c : TemporalMove.Context} {strict : Bool}
  {sys : Machine TemporalMove.Store} {st mid last : TemporalMove.Store}
  {xs ys : List TemporalMove.Statement} {head : TemporalMove.Statement}
  {x : Start} {amt : Amount} {call : TemporalMove.Call} {out : Answer} {m : Mode}
  {v : DateValue} {src first second : Key} {k : Key} {exp : Expected}
variable {pendingRows : List TemporalMove.Statement} {e f : Env}
  {w t : World S} {a b : Calendars} {target : Object}

structure Frame (S : Type) where
  store : TemporalMove.Store
  env : Env
  world : World S
  calendars : Calendars

structure Ready (r : Host) (c : TemporalMove.Context) (f : Frame S)
    (remaining : List TemporalMove.Statement) : Prop where
  represented : State r c f.store f.env f.world f.calendars
  pending : Scope f.store f.env remaining

structure Transition (strict : Bool) (r : Host) (c : TemporalMove.Context) (s : Frame S)
    (head : TemporalMove.Statement) (t : Frame S) : Prop where
  machine : Trace (step c head) s.store () t.store
  effect : Effect strict r c s.env s.world s.calendars t.env t.world t.calendars head
  aligned : Matches strict r c s.store s.env s.world s.calendars t.env t.world t.calendars head
  retained : Extension s.world s.calendars t.world t.calendars

inductive Linked (strict : Bool) (r : Host) (c : TemporalMove.Context) :
    Frame S → List TemporalMove.Statement → List TemporalMove.Statement → Frame S → Prop where
  | stop {s rest} : Ready r c s rest → Linked strict r c s [] rest s
  | next {s m t x xs rest} :
    Ready r c s (x :: (xs ++ rest)) → Transition strict r c s x m →
    Linked strict r c m xs rest t → Linked strict r c s (x::xs) rest t

variable {start middle final : Frame S}

theorem initial (link : Linked strict r c start xs pendingRows final) :
    Ready r c start (xs ++ pendingRows) := by
  cases link with
  | stop ready => exact ready
  | next ready => exact ready

theorem terminal (link : Linked strict r c start xs pendingRows final) :
    Ready r c final pendingRows := by
  induction link with
  | stop ready => exact ready
  | next _ _ _ ih => exact ih

theorem machine (link : Linked strict r c start xs pendingRows final) :
    Executes c start.store xs final.store := by
  induction link with
  | stop => exact empty.mpr rfl
  | next _ one _ ih => exact cons.mpr ⟨_,one.machine,ih⟩

theorem concrete (link : Linked strict r c start xs pendingRows final) :
    TemporalMove.Executes strict r c start.env start.world start.calendars xs
      final.env final.world final.calendars := by
  induction link with
  | stop => exact .done
  | next _ one _ ih => exact .next one.effect ih

theorem retained (link : Linked strict r c start xs pendingRows final) :
    Extension start.world start.calendars final.world final.calendars := by
  induction link with
  | stop => exact TemporalDay.same (World.unchanged _) _
  | next _ one _ ih => exact one.retained.trans ih

theorem lift_step (strict : Bool) (ready : Ready r c start (head::pendingRows))
    (ran : Trace (step c head) start.store () last) :
    ∃ final, Transition strict r c start head final ∧
      Ready r c final pendingRows ∧ final.store = last := by
  obtain ⟨f,t,b,effect,aligned,ext,scope,state⟩ :=
    advances strict ready.represented ready.pending ran
  exact ⟨⟨last,f,t,b⟩,⟨ran,effect,aligned,ext⟩,⟨state,scope⟩,rfl⟩

theorem lift (strict : Bool) (ready : Ready r c start (xs ++ pendingRows))
    (ran : Executes c start.store xs last) :
    ∃ final, Linked strict r c start xs pendingRows final ∧ final.store = last := by
  induction xs generalizing start with
  | nil =>
    exact ⟨start,.stop ready,empty.mp ran⟩
  | cons head rest ih =>
    obtain ⟨_,front,tail⟩ := cons.mp ran
    obtain ⟨_,step,prepared,rfl⟩ := lift_step strict ready front
    obtain ⟨_,more,eq⟩ := ih prepared tail
    exact ⟨_,.next ready step more,eq⟩

theorem linked_iff (ready : Ready r c start (xs ++ pendingRows)) :
    (∃ final, Linked strict r c start xs pendingRows final ∧ final.store = last) ↔
      Executes c start.store xs last := by
  refine ⟨?_,lift strict ready⟩
  rintro ⟨_,linked,rfl⟩
  exact machine linked

end JsProof.Test262.TemporalMoveComposition
