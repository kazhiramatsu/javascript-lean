import Test262SmShellRequest

/-!
Rebind, advance or inspect. Every generator invocation in the script is checked in order. A failed helper cannot be followed by an apparent successful assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmShell
open Values (Text)
open SmDelegate (Shape Route produced terminal receipt supply supplied)

def installed (other : Bool) (out : ResultCell × Cursor × Frame) :=
  (out.1,if other then {out.2.2 with sibling := out.2.1} else {out.2.2 with primary := out.2.1})

def Accessed (s : Frame) (who : Target) (reply : ResultCell × Frame) : Prop :=
  match who with
  | .inner => invoke s (visible s who) = reply
  | _ =>
    match visible s who with
    | .native =>
      let other := match who with | .sibling => true | _ => false
      ∃ out, Requested s (if other then s.sibling else s.primary) out ∧ installed other out = reply
    | replacement => invoke s replacement = reply

theorem updated_iff {s other reply} :
    update s other = reply ↔
    ∃ out, Requested s (if other then s.sibling else s.primary) out ∧ installed other out = reply := by
  constructor
  · rintro rfl;exact ⟨_,request_iff.mp rfl,rfl⟩
  · rintro ⟨out,ran,rfl⟩
    cases request_iff.mpr ran;rfl

theorem access_iff {s who reply} : access s who = reply ↔ Accessed s who reply := by
  cases who with
  | inner => exact Iff.rfl
  | viaOriginal => exact updated_iff (other := false)
  | primary | sibling =>
    unfold access Accessed
    cases visible s _ <;> first | exact Iff.rfl | exact updated_iff

def fresh (s : Frame) (input : Source) (entry : Entry) : Frame :=
  {input,entry,log := s.log,calls := s.calls}

def step (s : Frame) : Instruction → Option Frame
  | .create input entry => some (fresh s input entry)
  | .replace fn => some {s with holding := fn}
  | .saw log => if s.log = log then some s else none
  | .check who expected =>
    let (a,t) := access s who
    if a = expected then some t else none

inductive Did (s : Frame) : Instruction → Frame → Prop where
  | create : Did s (.create input entry) (fresh s input entry)
  | replace : Did s (.replace fn) {s with holding := fn}
  | saw : Did s (.saw s.log) s
  | check (got : Accessed s who (expected,t)) : Did s (.check who expected) t

theorem step_iff {s item t} : step s item = some t ↔ Did s item t := by
  constructor
  · intro ok
    cases item with
    | create => cases ok;exact .create
    | replace => cases ok;exact .replace
    | saw log =>
      rw [step] at ok
      split at ok
      · rename_i eq;cases ok;cases eq;exact .saw
      · cases ok
    | check who expected =>
      rw [step] at ok
      cases result : access s who with
      | mk a u =>
        rw [result] at ok
        dsimp only at ok
        split at ok
        · rename_i eq;cases ok;cases eq;exact .check (access_iff.mp result)
        · cases ok
  · intro rule
    cases rule with
    | create | replace => rfl
    | saw => rw [step,ite_eq_left rfl]
    | check got =>
      rw [step,access_iff.mpr got]
      dsimp only
      rw [ite_eq_left rfl]

def run : Frame → Program → Option Frame
  | s,[] => some s
  | s,item::xs => do run (← step s item) xs

inductive Ran : Frame → Program → Frame → Prop where
  | nil : Ran s [] s
  | cons (one : Did s item t) (rest : Ran t xs u) : Ran s (item::xs) u

theorem run_iff {s p t} : run s p = some t ↔ Ran s p t := by
  constructor
  · intro ok
    induction p generalizing s with
    | nil => cases ok;exact .nil
    | cons item p ih =>
      obtain ⟨u,one,tail⟩ := YieldDelegate.unpack ok
      exact .cons (step_iff.mp one) (ih tail)
  · intro proof
    induction proof with
    | nil => rfl
    | cons did _ ih => rw [run,step_iff.mpr did];exact ih

def initial : Frame := {input := .range 0, entry := .base}
def Runs (p : Program) := ∃ t, Ran initial p t
def approved (p : Program) := (run initial p).isSome

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved]
  constructor
  · intro ok
    cases seen : run initial p with
    | none => rw [seen] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp seen⟩
  · rintro ⟨t,seen⟩
    rw [run_iff.mpr seen];rfl

end JsProof.Test262.SmShell
