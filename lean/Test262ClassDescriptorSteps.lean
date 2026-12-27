import Test262ClassDescriptorInspect

/-!
Normal Script commands, including the user-defined checks and their
destructive helper calls, execute in source order. The function registry
is changed only by class declarations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)


def Command.run (p : Program) (m : Machine) : Command → Option Machine
  | .define d => declare m d
  | .create n => do
    let (id,t) ← fresh m [num n]
    return ⟨put t "c" (.object id),m.scope⟩
  | .inspect name owner proto label => do
    return ⟨← ClassDescriptor.inspect p m name owner proto (.string label),m.scope⟩
  | .assign ref n => do
    let (_,t) ← Expr.eval m (.set ref n)
    return ⟨t,m.scope⟩
  | .same e n => do
    let (v,t) ← e.eval m
    guard (decide (v = num n))
    return ⟨t,m.scope⟩

def Step (p : Program) (m z : Machine) : Command → Prop
  | .define d => Declared m d z
  | .create n =>
    ∃ id t, Fresh m [num n] id t ∧ z = ⟨put t "c" (.object id),m.scope⟩
  | .inspect name owner proto label =>
    ∃ t, Inspected p m name owner proto (.string label) t ∧ z = ⟨t,m.scope⟩
  | .assign ref n =>
    ∃ t, Evaluated m (num n) t (.set ref n) ∧ z = ⟨t,m.scope⟩
  | .same e n =>
    ∃ t, Evaluated m (num n) t e ∧ z = ⟨t,m.scope⟩

def executeAll (p : Program) (m : Machine) : List Command → Option Machine
  | [] => some m
  | x::xs => do executeAll p (← x.run p m) xs

inductive Steps (p : Program) : Machine → List Command → Machine → Prop where
  | nil : Steps p m [] m
  | next : Step p m z cmd → Steps p z xs t → Steps p m (cmd::xs) t

variable {p : Program} {m t : Machine} {cmd : Command} {xs : List Command}

theorem step_iff : cmd.run p m = some t ↔ Step p m t cmd := by
  cases cmd with
  | define d => exact declare_iff
  | create n =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
      cases done
      exact ⟨_,_,fresh_iff.mp ran,rfl⟩
    · rintro ⟨_,_,ran,rfl⟩
      exact repack (fresh_iff.mpr ran) rfl
  | inspect name owner proto label =>
    constructor
    · intro ok
      obtain ⟨_,ran,done⟩ := unpack ok
      cases done
      exact ⟨_,inspected_iff.mp ran,rfl⟩
    · rintro ⟨_,ran,rfl⟩
      exact repack (inspected_iff.mpr ran) rfl
  | assign ref n =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
      cases done
      have proof := eval_iff.mp ran
      exact ⟨_,⟨rfl,proof.2⟩,rfl⟩
    · rintro ⟨_,ran,rfl⟩
      exact repack (eval_iff.mpr ran) rfl
  | same e n =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,ran,ok⟩ := unpack ok
      obtain ⟨_,same,done⟩ := unpack ok
      cases done
      rw [of_decide_eq_true (guarded same)] at ran
      exact ⟨_,eval_iff.mp ran,rfl⟩
    · rintro ⟨_,ran,rfl⟩
      exact repack (eval_iff.mpr ran) (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl)

theorem steps_iff : executeAll p m xs = some t ↔ Steps p m xs t := by
  constructor
  · intro ok
    induction xs generalizing m with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .next (step_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next first _ ih => exact repack (step_iff.mpr first) ih
end JsProof.Test262.ClassDescriptor
