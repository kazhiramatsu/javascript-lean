import FlowForOfLiveStep

/-!
A source count only bounds the protocol. The last pull must exhaust
the collection and the earlier pulls must all deliver one item. Every
successful trace is characterized by its exact length and ordered edits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfLiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ForOf.Live (Atom Sample Collection Edit Changed Edited registered keyedKind)
variable {c d : Collection} {e : Edit} {es fs : List Edit}
open ForOf.Live (Scan Pull Body Goal Iterated)
variable {s t : World} {out : Scan} {x : Sample} {j n : Nat} {b : Body}
  {xs : List Sample} {p : Program}

def stop : Code World Unit := next.bind fun
  | .done => .done ()
  | .item _ _ => .blocked "extra item"

theorem stop_iff : Trace stop s () t ↔ Pull s.data s.cursor .done ∧ s = t := by
  rw [stop,bind_iff]
  constructor
  · rintro ⟨o,m,tr,tail⟩
    obtain ⟨seen,rfl⟩ := next_iff.mp tr
    cases o with
    | done => exact ⟨seen,(done_iff.mp tail).2⟩
    | item => cases trace_iff.mp tail
  · rintro ⟨seen,rfl⟩
    exact ⟨.done,s,next_iff.mpr ⟨seen,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩

def step (b : Body) : Code World Sample := next.bind fun
  | .done => .blocked "early exhaustion"
  | .item x j => (body b x j).bind fun _ => .done x

theorem step_iff : Trace (step b) s x t ↔
    ∃ j, Pull s.data s.cursor (.item x j) ∧ Trace (body b x j) s () t := by
  rw [step,bind_iff]
  constructor
  · rintro ⟨o,m,tr,tail⟩
    obtain ⟨seen,rfl⟩ := next_iff.mp tr
    cases o with
    | done => cases trace_iff.mp tail
    | item v i =>
      obtain ⟨_,act,done⟩ := then_iff.mp tail
      obtain ⟨rfl,rfl⟩ := done_iff.mp done
      exact ⟨i,seen,act⟩
  · rintro ⟨i,seen,act⟩
    exact ⟨.item x i,s,next_iff.mpr ⟨seen,rfl⟩,
      then_iff.mpr ⟨t,act,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

def run (b : Body) : Nat → Code World (List Sample)
  | 0 => stop.bind fun _ => .done []
  | n+1 => (step b).bind fun x => (run b n).bind fun rest => .done (x::rest)

theorem run_iff :
    Trace (run b n) s xs t ↔ Iterated b s xs t ∧ xs.length = n := by
  induction n generalizing s xs with
  | zero =>
    rw [run,then_iff]
    constructor
    · rintro ⟨_,stopped,done⟩
      obtain ⟨rfl,rfl⟩ := done_iff.mp done
      obtain ⟨seen,rfl⟩ := stop_iff.mp stopped
      exact ⟨.stop seen,rfl⟩
    · rintro ⟨h,eq⟩
      cases h with
      | more => cases eq
      | stop seen => exact ⟨_,stop_iff.mpr ⟨seen,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩
  | succ n ih =>
    rw [run,bind_iff]
    constructor
    · rintro ⟨x,m,next,rest⟩
      obtain ⟨j,pulled,act⟩ := step_iff.mp next
      obtain ⟨same,d,edits,rfl⟩ := body_iff.mp act
      obtain ⟨ys,_,suffix,last⟩ := bind_iff.mp rest
      obtain ⟨rfl,rfl⟩ := done_iff.mp last
      obtain ⟨more,len⟩ := ih.mp suffix
      exact ⟨.more pulled same edits more,congrArg Nat.succ len⟩
    · rintro ⟨h,eq⟩
      cases h with
      | stop => cases eq
      | more pulled same edits more =>
        exact ⟨_,_,step_iff.mpr ⟨_,pulled,body_iff.mpr ⟨same,_,edits,rfl⟩⟩,
          bind_iff.mpr ⟨_,_,ih.mpr ⟨more,Nat.succ.inj eq⟩,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

end JsProof.Test262.ForOfLiveComposition
