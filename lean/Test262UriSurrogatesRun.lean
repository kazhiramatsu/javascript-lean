import Test262UriSurrogatesPlan

/-!
Each successful URIError handler continues the innermost loop and skips the failure arm. The outer count increments once per row. A nested table causes one distinct heap allocation per inner call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriSurrogates
open JsProof.Values JsProof.Objects
open UriCodec (Mode)
open UriReject (Ready Repeated)
open ErrorFamily (World)
open Arrays (maxLength slot)

def Visit (a : Program) (i j : Nat) (h t : World) :=
  Probe a i j ∧ UriLiteral.Observed h .catchInstance t

def Outer (a : Program) (i : Nat) :=
  Repeated (Visit a i) 0 a.shape.width

def Traversed (a : Program) := Repeated (Outer a) a.lo a.rows

theorem stop (ok : Covers a) : a.lo + a.rows = a.hi + 1 := by
  rw [Program.rows,← Nat.add_assoc,Nat.add_sub_of_le ok.interval.2.1]

theorem Covers.traversed (ok : Covers a) (ready : Ready h) :
    ∃ t, Ready t ∧ Traversed a h t := by
  apply UriReject.repeat_all _ _ _ ready
  intro i left right world good
  rw [stop ok] at right
  apply UriReject.repeat_all _ _ _ good
  intro j _ inside before stable
  rw [Nat.zero_add] at inside
  obtain ⟨after,fine,seen⟩ := UriLiteral.observe stable .catchInstance .absent
  exact ⟨after,fine,ok.probes i left (Nat.le_of_lt_succ right) j inside,seen⟩

theorem Outer.size (ok : Outer a i h t) : t.heap.nodes.length = h.heap.nodes.length + a.shape.width := by
  have byOne := Repeated.growth (k:=1) ok (fun _ _ _ seen => seen.2.allocations)
  rw [Nat.mul_one] at byOne
  exact byOne

theorem Traversed.size (ok : Traversed a h t) :
    t.heap.nodes.length = h.heap.nodes.length + a.rows*a.shape.width :=
  Repeated.growth ok (fun _ _ _ row => Outer.size row)

theorem Covers.counters (ok : Covers a) (lo : a.lo ≤ i) (hi : i ≤ a.hi)
    (inside : j < a.shape.width) :
    (Number.ofNat (i-a.lo+1)).finiteUnits = some (false,(i-a.lo+1)*2^1074) ∧
    (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074) ∧
    (Number.ofNat (j+1)).finiteUnits = some (false,(j+1)*2^1074) ∧
    i-a.lo+1 = i+1-a.lo := by
  have b : i+1 ≤ 2^53 := Nat.le_trans (Nat.lt_of_le_of_lt hi ok.interval.2.2) (by decide)
  have c : a.shape.width ≤ maxLength := by
    have safe := ok.safe
    cases eq : a.shape with
    | table xs =>
      rw [eq,Shape.safe,Bool.and_eq_true,decide_eq_true_eq] at safe
      exact safe.1.2
    | _ => exact (by decide : 1 ≤ maxLength)
  exact ⟨Number.natural_exact (Nat.le_trans (Nat.succ_le_succ (Nat.sub_le _ _)) b),
    Number.natural_exact b,Number.natural_exact (Nat.le_trans inside (Nat.le_trans c (by decide))),
    (Nat.succ_sub lo).symm⟩

structure Exit where
  value : Datum
  index : Nat
  count : Nat
  previous : Option Nat
  first : Nat
  errors : Nat
  inner : Option Nat
  res : Option Bool
  deriving Repr

def finish (a : Program) : Exit :=
  let flag := match a.shape with
    | .table _ => (some a.shape.width,some true)
    | _ => (none,none)
  ⟨.undef,a.hi+1,a.rows,none,0,0,flag.1,flag.2⟩

def Executes (a : Program) (h t : World) (out : Exit) :=
  Ready h ∧ Traversed a h t ∧ out = finish a

theorem postcondition (ok : Executes a h t out) :
    out.value = .undef ∧ out.errors = 0 ∧ out.index = a.hi+1 ∧ out.count = a.rows ∧
    out.previous = none ∧ out.first = 0 ∧
    t.heap.nodes.length = h.heap.nodes.length + out.count*a.shape.width := by
  obtain ⟨_,run,rfl⟩ := ok
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,run.size⟩

end JsProof.Test262.UriSurrogates
