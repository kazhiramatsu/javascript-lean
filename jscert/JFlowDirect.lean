import JFlowLocals

/-!
A successful direct write replaces the first visible cell, preserves
the number of frames and leaves every other lookup unchanged. Resolving
a read-only local fails without committing a write.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Direct
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers
variable {name x : String} {v old : Val} {w : Bool} {f : Flow.Frame} {fs : List Flow.Frame}

def result {A : Type} (write : Bool) (next : A) : Flow.Exit (A × Option Nat) :=
  if write then .ok (next,none) else .error .typeError

def replace (name : String) (v : Val) : Flow.Frame → Flow.Frame
  | [] => []
  | c :: rest =>
    if c.name == name then {c with place := .direct v} :: rest
    else c :: replace name v rest

theorem write_frame (found : f.find? (fun c => c.name == name) = some ⟨name,.direct old,w⟩) :
    Env.writeFrame name v f = some (result w (replace name v f)) := by
  induction f with
  | nil => cases found
  | cons c rest ih =>
    rw [List.find?_cons] at found
    rw [Env.writeFrame,replace]
    cases eq : (c.name == name) <;> rw [eq] at found
    · dsimp only at found
      rw [ih found]
      cases w <;> rfl
    · cases Option.some.inj found
      cases w <;> rfl

theorem replaced_here (found : f.find? (fun c => c.name == name) = some ⟨name,.direct old,w⟩) :
    (replace name v f).find? (fun c => c.name == name) = some ⟨name,.direct v,w⟩ := by
  induction f with
  | nil => cases found
  | cons c rest ih =>
    rw [List.find?_cons] at found
    rw [replace]
    cases eq : (c.name == name) <;> rw [eq] at found
    · dsimp only at found
      rw [ite_eq_right (by decide),List.find?_cons,eq]
      exact ih found
    · cases Option.some.inj found
      rw [ite_eq_left rfl,List.find?_cons]
      dsimp only at eq ⊢
      rw [eq]

theorem match_key (hit : (x == name) = true) : x = name :=
  @of_decide_eq_true _ (String.decEq x name) hit

theorem replaced_other (diff : x ≠ name) :
    (replace name v f).find? (fun c => c.name == x) = f.find? (fun c => c.name == x) := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    rw [replace]
    cases same : (c.name == name) with
    | false =>
      rw [ite_eq_right (by decide),List.find?_cons,List.find?_cons,ih]
    | true =>
      have ne : c.name ≠ x := fun hit => diff (hit.symm.trans (match_key same))
      have miss : (c.name == x) = false := @decide_eq_false _ (String.decEq c.name x) ne
      rw [ite_eq_left rfl,List.find?_cons,List.find?_cons]
      dsimp only
      rw [miss]

def update (name : String) (v : Val) : List Flow.Frame → List Flow.Frame
  | [] => []
  | frame :: rest =>
    match frame.find? (fun c => c.name == name) with
    | none => frame :: update name v rest
    | some _ => replace name v frame :: rest

theorem depth : (update name v fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons frame rest ih =>
    rw [update]
    split
    · exact congrArg Nat.succ ih
    · rfl

theorem write (found : Env.find name fs = some ⟨name,.direct old,w⟩) :
    Env.write name v fs = some (result w (update name v fs)) := by
  induction fs with
  | nil => cases found
  | cons frame rest ih =>
    rw [Env.find] at found
    rw [Env.write,update]
    cases eq : frame.find? (fun c => c.name == name) with
    | none =>
      rw [eq] at found
      rw [Env.writeFrame_miss eq]
      dsimp only
      rw [ih found]
      cases w <;> rfl
    | some c =>
      rw [eq] at found
      cases Option.some.inj found
      rw [write_frame eq]
      cases w <;> rfl

theorem here (found : Env.find name fs = some ⟨name,.direct old,w⟩) :
    Env.find name (update name v fs) = some ⟨name,.direct v,w⟩ := by
  induction fs with
  | nil => cases found
  | cons frame rest ih =>
    rw [Env.find] at found
    rw [update]
    cases eq : frame.find? (fun c => c.name == name) <;> rw [eq] at found
    · dsimp only
      rw [Env.find,eq]
      exact ih found
    · cases Option.some.inj found
      dsimp only
      rw [Env.find,replaced_here eq]

theorem other (diff : x ≠ name) :
    Env.find x (update name v fs) = Env.find x fs := by
  induction fs with
  | nil => rfl
  | cons frame rest ih =>
    rw [update]
    split
    · rw [Env.find,Env.find,ih]
    · rw [Env.find,Env.find,replaced_other diff]

end JsProof.JSCert.FlowBridge.Direct
