import Test262ArrayLockedEffects

/-!
Connect universal callback checks with the ordinary dense forEach
semantics. Local receiver allocations do not escape the callback. Each
encoding must transport its row obligation to a successful callback.
Repeated equal values still have separate events at ascending indices.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum Reader)
open Assign (lengthKey indexKey)
open Assignment (Executes)
open Arrays (maxLength lengthDesc)
open Arrays.Locked (Ready Outside)
open Integrity (close)

namespace Each
open ArrayCallback.Dense (request ops buffer events)
variable {α : Type}

structure Complete (xs : List α) (goal : α → Prop) : Prop where
  covered : ∀ x ∈ xs, goal x
  bounded : xs.length ≤ maxLength
  trace : ∀ {S : Type} (h : Heap S) (call : Calls S) (fn i : ObjectId) (proto : Option ObjectId)
    (encode : α → V) (succeeds : V → Bool),
    h.node i = some (buffer proto (xs.map encode)) →
    (∀ x ∈ xs, goal x → succeeds (encode x) = true) →
    ArrayCallback.Executes (ops call fn succeeds) h (request i fn)
      ⟨.normal .undef,h,events i fn 0 (xs.map encode)⟩

variable {xs : List α} {goal : α → Prop}

theorem all_map {encode : α → V} {fn : V → Bool}
    (ok : ∀ x ∈ xs, fn (encode x) = true) : (xs.map encode).all fn = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons,List.all_cons]
    exact Bool.and_eq_true_iff.mpr ⟨ok a (.head _),ih (fun x m => ok x (.tail _ m))⟩

theorem complete (small : xs.length ≤ maxLength) (checked : ∀ x ∈ xs, goal x) :
    Complete xs goal := by
  refine ⟨checked,small,?_⟩
  intro S h call fn i proto encode succeeds node ok
  refine ArrayCallback.Dense.executes call fn node ?_ ?_
  · rw [List.length_map];exact small
  · exact all_map (fun x mem => ok x mem (checked x mem))

end Each

def Program.indices (p : Program) (f : Factory) := [f.size,f.size+p.offset,p.last]

def Program.safe (p : Program) (f : Factory) :=
  f.good && (p.indices f).all fun i => decide (f.size ≤ i ∧ i < maxLength)

def PerFactory (p : Program) (f : Factory) : Prop :=
  ∃ o, Made f o ∧ Ready o f.size ∧
    Each.Complete (p.indices f) (fun i => f.size ≤ i ∧ i < maxLength ∧ ∀ S, Refused S o f.size i)

variable {p : Program} {f : Factory}

theorem examined (ok : p.safe f = true) : PerFactory p f := by
  obtain ⟨good,bounds⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨o,made,ready⟩ := constructed f good
  refine ⟨o,made,ready,Each.complete (by exact show 3 ≤ maxLength from by decide) ?_⟩
  rw [Values.checked_all] at bounds
  intro i mem
  obtain ⟨lo,hi⟩ := of_decide_eq_true (bounds i mem)
  exact ⟨lo,hi,fun _ => refused ready lo hi⟩

def acceptedIndex (n : Nat) : V → Bool
  | .primitive (.number x) =>
    match Arrays.asLength x with
    | some j => decide (n ≤ j ∧ j < maxLength)
    | none => false
  | _ => false

theorem PerFactory.trace {S : Type} (ok : PerFactory p f) (h : Heap S)
    (call : Calls S) (fn i : ObjectId) (proto : Option ObjectId)
    (node : h.node i = some (ArrayCallback.Dense.buffer proto
      ((p.indices f).map fun n => Value.primitive (.number (.ofNat n))))) :
    ∃ o, Made f o ∧
      ArrayCallback.Executes (ArrayCallback.Dense.ops call fn (acceptedIndex f.size)) h
        (ArrayCallback.Dense.request i fn)
        ⟨.normal .undef,h,ArrayCallback.Dense.events i fn 0
          ((p.indices f).map fun n => Value.primitive (.number (.ofNat n)))⟩ ∧
      ∀ j ∈ p.indices f, Refused S o f.size j := by
  obtain ⟨o,made,_,each⟩ := ok
  refine ⟨o,made,each.trace h call fn i proto _ _ node ?_,fun j mem => (each.covered j mem).2.2 S⟩
  intro j _ proof
  obtain ⟨later,idx,_⟩ := proof
  rw [acceptedIndex,Arrays.asLength_natural (Nat.le_of_lt idx)]
  exact decide_eq_true ⟨later,idx⟩
end JsProof.Test262.ArrayLocked
