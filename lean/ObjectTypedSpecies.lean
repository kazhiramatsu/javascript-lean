import ObjectSpeciesConstructor
import ObjectTypedArray

/-!
ECMA-262 (2025) §§23.2.4.1–2. SpeciesConstructor and Construct run in
sequence on the receiver's heap. Read the returned object's slots and
buffer capacity only after both steps finish. The numeric size bound
applies only to a single size argument. A subarray call supplies a
buffer, an offset and possibly a length, so it has no such lower bound.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Species
open Values

open Outcome (after Follows Then)

inductive Arguments where
  | size (n : Nat)
  | region (buffer : ObjectId) (offset : Nat) (length : Option Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def number (n : Nat) : Value := .primitive (.number (.ofNat n))

def Arguments.values : Arguments → List Value
  | .size n => [number n]
  | .region b off len => [.object b,number off] ++ (len.map number).toList

def Arguments.minimum : Arguments → Nat
  | .size n => n
  | .region .. => 0

def big : Element → Bool
  | .bigInt64 | .bigUint64 => true
  | _ => false

structure Ops (S : Type) where
  select : SpeciesConstructor.Ops S
  construct : ObjectId → Arguments → Heap S → Option (Outcome S Value)
  slots : Heap S → Slots
  load : Heap S → Observe

variable {S : Type}

def check (k : Element) (args : Arguments) (w : Witness) : Completion Witness :=
  match w.length with
  | none => .typeError
  | some n =>
    if n < args.minimum then .typeError
    else if big w.view.element = big k then .normal w else .typeError

def finish (ops : Ops S) (k : Element) (args : Arguments) (v : Value) (h : Heap S) :
    Completion Witness :=
  match validate (ops.slots h) (ops.load h) v with
  | .normal w => check k args w
  | .typeError => .typeError
  | .throwValue e => .throwValue e

def create (ops : Ops S) (k : Element) (args : Arguments) (ctor : ObjectId) (h : Heap S) :=
  after (ops.construct ctor args h) (fun v t => some (finish ops k args v t,t))

def run (ops : Ops S) (w : Witness) (args : Arguments) (h : Heap S) :=
  after (SpeciesConstructor.run ops.select h w.id) (create ops w.view.element args)

def Created (ops : Ops S) (k : Element) (args : Arguments) (ctor : ObjectId) (h : Heap S) :=
  Then (ops.construct ctor args h) (fun v t out => (finish ops k args v t,t) = out)

def Produced (ops : Ops S) (w : Witness) (args : Arguments) (h : Heap S) :=
  Follows (SpeciesConstructor.Selected ops.select h w.id) (Created ops w.view.element args)

variable {ops : Ops S} {h t : Heap S} {w candidate : Witness} {k : Element}
  {args : Arguments} {ctor : ObjectId} {v : Value}

theorem create_iff : create ops k args ctor h = some out ↔ Created ops k args ctor h out :=
  Outcome.then_iff (fun _ _ => ⟨Option.some.inj,congrArg some⟩)

theorem run_iff : run ops w args h = some out ↔ Produced ops w args h out :=
  Outcome.after_iff (fun _ => SpeciesConstructor.run_iff) (fun _ _ => create_iff)

theorem unique (one : Produced ops w args h x) (two : Produced ops w args h y) : x = y :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

structure Sufficient (k : Element) (args : Arguments) (w : Witness) : Prop where
  length : ∃ n, w.length = some n ∧ args.minimum ≤ n
  content : big w.view.element = big k

theorem checked : check k args w = .normal candidate ↔ w = candidate ∧ Sufficient k args w := by
  constructor
  · intro eq
    rw [check] at eq
    cases len : w.length with
    | none => rw [len] at eq;cases eq
    | some n =>
      rw [len] at eq
      dsimp only at eq
      split at eq
      · cases eq
      · rename_i enough
        split at eq
        · rename_i same
          cases eq
          exact ⟨rfl,⟨⟨n,len,Nat.le_of_not_lt enough⟩,same⟩⟩
        · cases eq
  · rintro ⟨rfl,⟨⟨n,len,enough⟩,same⟩⟩
    rw [check,len]
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge enough),ite_eq_left same]

theorem validated : finish ops k args v h = .normal w ↔
    validate (ops.slots h) (ops.load h) v = .normal w ∧ Sufficient k args w := by
  constructor
  · intro eq
    rw [finish] at eq
    cases status : validate (ops.slots h) (ops.load h) v with
    | normal result =>
      rw [status] at eq
      obtain ⟨rfl,yes⟩ := checked.mp eq
      exact ⟨rfl,yes⟩
    | _ => rw [status] at eq;cases eq
  · rintro ⟨valid,enough⟩
    rw [finish,valid]
    exact checked.mpr ⟨rfl,enough⟩

theorem produced (done : Produced ops w args h (.normal candidate,t)) :
    Sufficient w.view.element args candidate ∧
    ∃ ctor mid, SpeciesConstructor.Selected ops.select h w.id (.normal ctor,mid) ∧
      ops.construct ctor args mid = some (.normal (.object candidate.id),t) ∧
      validate (ops.slots t) (ops.load t) (.object candidate.id) = .normal candidate := by
  cases done with
  | normal chosen built =>
    cases built with
    | normal made final =>
      have status := congrArg Prod.fst final
      have stored := congrArg Prod.snd final
      dsimp only at status stored
      cases stored
      obtain ⟨present,enough⟩ := validated.mp status
      obtain ⟨i,v,n,rfl,_,_,_,rfl⟩ := accepted_iff.mp present
      exact ⟨enough,_,_,chosen,made,present⟩

theorem short (size : w.length = some m) (insufficient : m < n) (k : Element) :
    check k (.size n) w = .typeError := by
  rw [check,size]
  exact ite_eq_left insufficient

theorem region (size : w.length = some m) (same : big w.view.element = big k)
    (buffer off len) : check k (.region buffer off len) w = .normal w :=
  checked.mpr ⟨rfl,⟨⟨m,size,Nat.zero_le _⟩,same⟩⟩

theorem different (ne : big w.view.element ≠ big k) (args : Arguments) :
    check k args w = .typeError := by
  rw [check]
  cases w.length with
  | none => rfl
  | some n =>
    dsimp only
    rw [ite_eq_right ne]
    split <;> rfl

end JsProof.Objects.TypedArrays.Species
