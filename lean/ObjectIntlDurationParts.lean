import ObjectIntlDurationLimb
import ObjectIntlResultEntries

/-!
Common seven-unit bag. Insertion order is decreasing significance.
ToDurationRecord uses a different Get order. Object spreading over
these enumerable own data properties keeps the same names, descriptors
and order. The new value of an existing computed key stays in place.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Values
open Digits.Access (Entries literal)
open Options (ascii)

def sequence : List Axis := [.days,.hours,.minutes,.seconds,.milliseconds,.microseconds,.nanoseconds]

structure Parts where
  read : Axis → Nat

def blank : Parts := ⟨fun _ => 0⟩
def Parts.set (p : Parts) (k : Axis) (n : Nat) : Parts :=
  ⟨fun x => if x = k then n else p.read x⟩

def Parts.bump (p : Parts) := p.set .nanoseconds (p.read .nanoseconds + 1)
def Precise (p : Parts) := ∀ k, Accurate (p.read k)

theorem blank_ok : Precise blank := fun _ => within (n:=0) (by decide)

theorem Precise.set {p : Parts} (ok : Precise p) (k : Axis) {n : Nat}
    (valid : Accurate n) : Precise (p.set k n) := by
  intro x
  change Accurate (if x = k then n else p.read x)
  by_cases eq : x = k
  · rw [ite_eq_left eq]
    exact valid
  · rw [ite_eq_right eq]
    exact ok x

theorem Precise.bump {p : Parts} (ok : Precise p)
    (bound : p.read .nanoseconds + 1 ≤ 2^53) : Precise p.bump :=
  ok.set _ (within bound)

def Parts.value (p : Parts) (neg : Bool) (k : Axis) : Value :=
  .primitive (.number (signed neg (p.read k)))

def Parts.bag (p : Parts) (neg : Bool) : Entries :=
  sequence.map fun k => (k.name,p.value neg k)

def Parts.record (p : Parts) (neg : Bool) : Record :=
  { days:=integerOf neg (p.read .days), hours:=integerOf neg (p.read .hours),
    minutes:=integerOf neg (p.read .minutes), seconds:=integerOf neg (p.read .seconds),
    milliseconds:=integerOf neg (p.read .milliseconds),
    microseconds:=integerOf neg (p.read .microseconds),
    nanoseconds:=integerOf neg (p.read .nanoseconds) }

def labels := sequence.map fun k => ascii k.name

def Parts.payload (p : Parts) (neg : Bool) (name : Text) : Value :=
  match sequence.find? (fun k => decide (ascii k.name = name)) with
  | some k => p.value neg k
  | none => .undef

theorem descriptor (p : Parts) (neg : Bool) :
    literal (p.bag neg) = ResultTable.result (p.payload neg) labels := by
  rfl

theorem ordered : ResultTable.Good labels :=
  ResultTable.admitted (by kernel_rfl)

theorem property (p : Parts) (neg : Bool) {k : Axis} (mem : k ∈ sequence) :
    (literal (p.bag neg)).own (.string (ascii k.name)) = some (.fresh (p.value neg k)) := by
  rw [descriptor]
  have name : ascii k.name ∈ labels := by
    have lift {ks : List Axis} (m : k ∈ ks) :
        ascii k.name ∈ ks.map (fun x => ascii x.name) := by
      induction m with
      | head => exact .head _
      | tail _ _ ih => exact .tail _ ih
    exact lift mem
  rw [ResultTable.own name]
  unfold sequence at mem
  repeat' first | rfl | cases ‹List.Mem (α:=Axis) _ _›

theorem enumerate {p : Parts} {h : Store} {i neg} (data : h.node i = some (literal (p.bag neg)))
    (call : Calls Unit) :
    ∃ a j, Enumerate.Enumerates (Enumerate.ordinary ResultTable.factory call Assign.noBox) h
      (.enumerable .keys) (.object i) a ∧ a.result = .normal j ∧
      Enumerate.Created ResultTable.factory h (labels.map Enumerate.spelling) j a.heap := by
  rw [descriptor] at data
  exact ordered.visible data _ call _

end JsProof.Objects.Intl.Duration
