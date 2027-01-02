import JModelModuleDelegatedDrive

/-!
A program is a sequence of Flow commands. Concatenation preserves the
intermediate global and external host state. The last yielded element
is followed by a distinct transition through a host request frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DelegatedRun
open Test262.DynamicYieldStar
open DelegatedPull (serve Code)
open DelegatedDrive (command command_iff)
open Flow
variable {α : Type} {host : Host α} {s t : α} {g k : Global}
  {ops tail : List Instruction}

def plan : List Instruction → Code α Unit
  | [] => .done ()
  | i :: rest => (command i).bind fun _ => plan rest

def Walk (host : Host α) (ops : List Instruction) (g : Global) (s : α) (k : Global) (t : α) :=
  VM.Trace (serve host) (VM.start (plan ops) (g,s)) (VM.start (.done ()) (k,t))

theorem cons {op : Instruction} :
    Walk host (op::ops) g s k t ↔
      ∃ u w, step host g s op = some (u,w) ∧ Walk host ops u w k t := by
  rw [Walk,VM.execution_iff,plan,Runs.bind_iff]
  constructor
  · rintro ⟨_,⟨u,w⟩,ran,rest⟩
    exact ⟨u,w,command_iff.mp ran,VM.execution_iff.mpr rest⟩
  · rintro ⟨u,w,ran,rest⟩
    exact ⟨(),(u,w),command_iff.mpr ran,VM.execution_iff.mp rest⟩

theorem walk_iff : Walk host ops g s k t ↔ execute host g s ops = some (k,t) := by
  induction ops generalizing g s with
  | nil =>
    rw [Walk,VM.execution_iff,plan,Runs.done_iff,execute]
    exact ⟨fun h => congrArg some h.2,fun h => ⟨rfl,Option.some.inj h⟩⟩
  | cons i ops ih =>
    rw [cons,execute]
    constructor
    · rintro ⟨u,w,ran,rest⟩
      exact Objects.Assign.bind_some_iff.mpr ⟨_,ran,ih.mp rest⟩
    · intro h
      obtain ⟨⟨u,w⟩,ran,rest⟩ := Objects.Assign.bind_some_iff.mp h
      exact ⟨u,w,ran,ih.mpr rest⟩

theorem append : Walk host (ops ++ tail) g s k t ↔
    ∃ u w, Walk host ops g s u w ∧ Walk host tail u w k t := by
  induction ops generalizing g s with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro h; exact ⟨_,_,walk_iff.mpr rfl,h⟩
    · rintro ⟨_,_,first,h⟩
      have same := walk_iff.mp first
      cases same
      exact h
  | cons i l ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨u,w,ran,rest⟩
      obtain ⟨v,y,head,last⟩ := ih.mp rest
      exact ⟨v,y,cons.mpr ⟨u,w,ran,head⟩,last⟩
    · rintro ⟨v,y,head,last⟩
      obtain ⟨u,w,ran,rest⟩ := cons.mp head
      exact ⟨u,w,ran,ih.mpr ⟨v,y,rest,last⟩⟩

def atCursor (g : Global) (it : Cursor) := {g with iterator := some it}

theorem dispatch (start : Bool) :
    Walk host [.next] (atCursor g (.active start [])) s (atCursor g .completed) t ↔
      host missing s = some t := by
  rw [walk_iff,execute,step]
  dsimp only [atCursor,Option.bind_eq_bind,Option.bind_some,pull]
  cases host missing s with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some v => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

theorem after_end (host : Host α) (g : Global) (s : α) (n : Nat) :
    Walk host (List.replicate n .next) (atCursor g .completed) s (atCursor g .completed) s := by
  induction n with
  | zero => exact walk_iff.mpr rfl
  | succ n ih => exact cons.mpr ⟨_,_,rfl,ih⟩

end JsProof.JSCert.Registered.DelegatedRun
