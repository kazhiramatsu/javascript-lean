import Test262ComputedHomeSuper

/-!
A call through a descriptor or a method value uses the same lexical home. The assignment path verifies its actual RHS and reads the resulting global value. Each accepted operation contributes exactly one super call on the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedHome
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open ComputedAccess (fold Steps fold_iff)

def child (h : Store) (receiver : V) (home : ObjectId) (form : Form)
    (first : Text) (rhs : Option Nat) (passed : List V) : Option (Objects.Outcome State V) := do
  match form,rhs,passed with
  | .setter,some n,[v] =>
    guard (v = number n)
    let (.normal .undef,next) ← dispatch h home receiver first (some n) | none
    pure (.normal .undef,next)
  | .getter,none,[] | .method,none,[] =>
    let (.normal (.primitive (.text suffix)),next) ← dispatch h home receiver first none | none
    pure (.normal (text (first ++ suffix)),next)
  | _,_,_ => none

def invokeBody (rhs : Option Nat) : Objects.Calls State := fun id self passed h =>
  match Classes.lookup id h.extra.code with
  | some (.entry home form first) =>
    (child h self home form first rhs passed).getD (invalid h)
  | _ => invalid h

def Probe.actual (p : Probe) (home : ObjectId) (h : Store) : Option (Text × Store) := do
  let k ← p.name.convert ⟨true,false⟩
  let self : V := .object home
  match p.rhs with
  | some n =>
    let (.normal true,t) ← Objects.set (invokeBody p.rhs) h home k (number n) self h.nodes.length | none
    pure (← t.extra.cell,t)
  | none =>
    let (.normal v,t) ← Objects.get (invokeBody none) h home k self h.nodes.length | none
    if p.invoke then
      let .object id := v | none
      let (.normal (.primitive (.text s)),u) := invokeBody none id self [] t | none
      pure (s,u)
    else
      let .primitive (.text s) := v | none
      pure (s,t)

def oneCall (home : ObjectId) (h after : Store) : Bool :=
  match after.extra.trace with
  | [] => false
  | e::events => decide (events = h.extra.trace ∧ e.home = home ∧ e.receiver = .object home)

theorem oneCall_iff {home h after} :
    oneCall home h after = true ↔
    ∃ e, after.extra.trace = e::h.extra.trace ∧ e.home = home ∧ e.receiver = .object home := by
  constructor
  · intro ok
    rw [oneCall] at ok
    cases recorded : after.extra.trace with
    | nil => rw [recorded] at ok; cases ok
    | cons e events =>
      rw [recorded] at ok
      have live : events = h.extra.trace ∧ e.home = home ∧ e.receiver = .object home :=
        of_decide_eq_true ok
      exact ⟨e,congrArg (List.cons e) live.1,live.2⟩
  · rintro ⟨event,trace,who⟩
    rw [oneCall,trace]
    exact decide_eq_true ⟨rfl,who⟩

def perform (home : ObjectId) (h : Store) (p : Probe) : Option Store := do
  let (v,next) ← p.actual home h
  if v = p.expected ∧ next.extra.valid = true ∧ oneCall home h next = true
    then some next else none

def Observed (home : ObjectId) (h : Store) (p : Probe) (t : Store) :=
  p.actual home h = some (p.expected,t) ∧ t.extra.valid = true ∧
  ∃ e, t.extra.trace = e::h.extra.trace ∧ e.home = home ∧ e.receiver = .object home

theorem perform_iff {home h p t} :
    perform home h p = some t ↔ Observed home h p t := by
  constructor
  · intro ok
    cases sample : p.actual home h with
    | none => rw [perform,sample] at ok; cases ok
    | some pair =>
      obtain ⟨v,next⟩ := pair
      simp only [perform,sample,Option.bind_eq_bind,Option.bind_some] at ok
      split at ok
      · rename_i pass
        cases ok
        rw [pass.1] at sample
        exact ⟨sample,pass.2.1,oneCall_iff.mp pass.2.2⟩
      · cases ok
  · rintro ⟨sample,valid,trace⟩
    simp only [perform,sample,Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left ⟨trivial,valid,oneCall_iff.mpr trace⟩]

end JsProof.Test262.ComputedHome
