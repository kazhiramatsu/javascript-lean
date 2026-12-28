import Test262ArrayShadowLocal

set_option backward.match.sparseCases false
namespace JsProof.Test262.ArrayShadow
open Objects
open DescriptorScripts (Store Statement Acts guard_then)

inductive Step where
  | perform (c : Command)
  | throws (cs : List Command)
  | inspect (a : Statement)
  deriving Repr, Lean.ToExpr

abbrev Program := List Step

def start (p : Program) : Store :=
  p.foldl (fun h a => match a with
    | .perform c => reserve h c
    | _ => h) initial

def step (strict : Bool) (h : Store) : Step → Option Store
  | .perform c => do
    let (.normal _,t) ← dispatch strict h c | none
    guard (!t.extra.invalid)
    return t
  | .throws cs => callback strict h cs
  | .inspect a => DescriptorScripts.step strict false h a

inductive Advances (strict : Bool) (h : Store) : Step → Store → Prop where
  | perform {c r t} : Does strict h c (.normal r,t) → t.extra.invalid = false →
      Advances strict h (.perform c) t
  | throws {cs u} : First strict (enter h cs) cs u → Advances strict h (.throws cs) (leave h u)
  | inspect {a t} : Acts strict false h a t → Advances strict h (.inspect a) t

def run (strict : Bool) (h : Store) : Program → Option Store
  | [] => some h
  | s::ss => do run strict (← step strict h s) ss

inductive Steps (strict : Bool) : Store → Program → Store → Prop where
  | done {h} : Steps strict h [] h
  | next {h s t b bs} : Advances strict h b s → Steps strict s bs t → Steps strict h (b::bs) t

variable {strict : Bool} {h t : Store} {b : Step} {p : Program}

theorem step_iff : step strict h b = some t ↔ Advances strict h b t := by
  constructor
  · cases b with
    | perform c =>
      intro yes
      rw [step] at yes
      obtain ⟨⟨r,u⟩,ran,ok⟩ := Assign.bind_some_iff.mp yes
      cases r with
      | normal _ =>
        obtain ⟨valid,eq⟩ := guard_then.mp ok
        cases eq
        exact .perform (dispatch_iff.mp ran) ((Bool.not_eq_true' _).mp valid)
      | _ => cases ok
    | throws cs =>
      intro ok
      obtain ⟨u,ran,rfl⟩ := callback_iff.mp ok
      exact .throws ran
    | inspect a => exact fun ok => .inspect (DescriptorScripts.step_iff.mp ok)
  · intro yes
    cases yes with
    | perform ran valid =>
      rw [step,dispatch_iff.mpr ran]
      exact guard_then.mpr ⟨(Bool.not_eq_true' _).mpr valid,rfl⟩
    | throws ran => exact callback_iff.mpr ⟨_,ran,rfl⟩
    | inspect holds => exact DescriptorScripts.step_iff.mpr holds

theorem run_iff : run strict h p = some t ↔ Steps strict h p t := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons b bs ih =>
    rw [run,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨u,adv,ran⟩
      exact .next (step_iff.mp adv) (ih.mp ran)
    · intro ok
      cases ok with
      | next adv ran => exact ⟨_,step_iff.mpr adv,ih.mpr ran⟩

def Verified (strict : Bool) (p : Program) := ∃ t, Steps strict (start p) p t

def accepts (strict : Bool) (p : Program) := (run strict (start p) p).isSome

theorem accepts_iff : accepts strict p = true ↔ Verified strict p := by
  unfold accepts
  constructor
  · intro ok
    cases ran : run strict (start p) p with
    | none => rw [ran] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp ran⟩
  · rintro ⟨t,ok⟩
    rw [run_iff.mpr ok];rfl

def check (p : Program) := accepts false p && accepts true p

theorem checked : check p = true ↔ ∀ mode, Verified mode p := by
  rw [check,Bool.and_eq_true_iff,accepts_iff,accepts_iff]
  exact ⟨fun proofs mode => by cases mode;exact proofs.1;exact proofs.2,
    fun proof => ⟨proof false,proof true⟩⟩

end JsProof.Test262.ArrayShadow
