import FlowBlockLeaveStep

/-!
The number of back edges is fixed by the source. The last guard
must fail exactly when that many increments have completed. Both the
label and the direction of a jump are checked before resuming.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BlockLeaveComposition
open Flow.Linear
open GeneratorMeta (V num)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open BlockBindings (Cmd Exit restore)
open BlockBindingsComposition (load load_eq run run_iff)
open BlockLeave (Frame Middle Counted)
variable {s t u : Frame} {cmd : Cmd} {c : Exit} {x : String} {z : V}
  {p : BlockLeave.Program} {strict : Bool} {m : Middle} {loop : Counted} {n : Nat}

def jump (cont : Bool) (label : String) (cmd : Cmd) : Code Frame Unit :=
  (run cmd).bind fun
  | .jump actual target => require (cont = actual ∧ label = target) (.done ())
  | _ => .blocked "expected a jump"

theorem jump_iff {cont label} :
    Trace (jump cont label cmd) s () t ↔ BlockBindings.Exec cmd s (.jump cont label) t := by
  rw [jump,bind_iff]
  constructor
  · rintro ⟨exit,u,exec,rest⟩
    cases exit <;> try (rw [Trace,trace_iff] at rest;cases rest;done)
    next k dest =>
      change Trace (require (cont = k ∧ label = dest) (.done ())) u () t at rest
      rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at rest
      obtain ⟨⟨rfl,rfl⟩,_,rfl⟩ := rest
      exact run_iff.mp exec
  · intro ok
    exact ⟨.jump cont label,t,run_iff.mpr ok,Flow.VM.execution_iff.mpr
      (require_iff.mpr ⟨⟨rfl,rfl⟩,Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩⟩)⟩

def nested (loop : Counted) : Code Frame Unit :=
  match loop.inner with
  | none => .done ()
  | some (limit,_) => zeroJ.bind fun _ => guardAt "j" limit true

theorem nested_iff : Trace (nested loop) s () t ↔
    BlockLeave.hits loop (.jump true loop.label) s = true ∧ s = t := by
  rw [nested,BlockLeave.hits,decide_eq_true (Eq.refl loop.label),Bool.true_and]
  cases loop.inner with
  | none => exact done_iff.trans (by simp only [true_and])
  | some pair =>
    obtain ⟨limit,body⟩ := pair
    dsimp only
    rw [then_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · rintro ⟨m,zero,inside⟩
      obtain ⟨value,rfl⟩ := zeroJ_iff.mp zero
      obtain ⟨yes,rfl⟩ := guardAt_iff.mp inside
      exact ⟨⟨value,yes⟩,rfl⟩
    · rintro ⟨⟨value,yes⟩,rfl⟩
      exact ⟨_,zeroJ_iff.mpr ⟨value,rfl⟩,guardAt_iff.mpr ⟨yes,rfl⟩⟩

def repeatLoop (loop : Counted) : Nat → Code Frame Unit
  | 0 => guardAt "i" loop.limit false
  | fuel + 1 => (guardAt "i" loop.limit true).bind fun _ =>
      (jump true loop.label loop.body).bind fun _ =>
      (nested loop).bind fun _ =>
      (ordinary BlockLeave.increment).bind fun _ => repeatLoop loop fuel

theorem repeat_iff : Trace (repeatLoop loop n) s () t ↔ BlockLeave.Turns loop n s t := by
  induction n generalizing s with
  | zero =>
    rw [repeatLoop,guardAt_iff]
    constructor
    · rintro ⟨stop,rfl⟩;exact .stop stop
    · intro path;cases path with | stop stop => exact ⟨stop,rfl⟩
  | succ n ih =>
    rw [repeatLoop,then_iff]
    constructor
    · rintro ⟨_,test,rest⟩
      obtain ⟨yes,rfl⟩ := guardAt_iff.mp test
      obtain ⟨_,branch,rest⟩ := then_iff.mp rest
      obtain ⟨_,check,rest⟩ := then_iff.mp rest
      obtain ⟨hit,rfl⟩ := nested_iff.mp check
      obtain ⟨_,tick,tail⟩ := then_iff.mp rest
      exact .more yes (jump_iff.mp branch) hit (ordinary_iff.mp tick) (ih.mp tail)
    · intro path
      cases path with
      | more yes body hit tick tail =>
        cases BlockLeave.joined hit
        exact ⟨_,guardAt_iff.mpr ⟨yes,rfl⟩,then_iff.mpr ⟨_,jump_iff.mpr body,
          then_iff.mpr ⟨_,nested_iff.mpr ⟨hit,rfl⟩,
            then_iff.mpr ⟨_,ordinary_iff.mpr tick,ih.mpr tail⟩⟩⟩⟩

def cross : Middle → Code Frame Unit
  | .straight => .done ()
  | .jump cont label body => jump cont label body
  | .counted loop => repeatLoop loop loop.limit

theorem cross_iff : Trace (cross m) s () t ↔ BlockLeave.Cross s m t := by
  cases m with
  | straight => exact done_iff.trans (and_iff_right rfl)
  | jump => exact jump_iff
  | counted => exact repeat_iff

end JsProof.Test262.BlockLeaveComposition
