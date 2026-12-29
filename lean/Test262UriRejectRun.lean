import Test262UriRejectPlan

/-!
Every successful catch transfers directly to the next iteration. The number of fresh errors is the product of the loop widths, while the outer script counter increases only once per row.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriReject
open JsProof.Values
open UriCodec (Mode escape Malformed)

open ErrorFamily (World)
def Row (a : Program) (b : Nat) :=
  Repeated (fun c => Caught a.mode (a.shape.input b c)) a.shape.first a.shape.count

def Traversed (a : Program) :=
  Repeated (Row a) a.lo a.rows

theorem Covers.traverse (ok : Covers a) (ready : Ready h) : ∃ t, Ready t ∧ Traversed a h t := by
  apply repeat_all _ _ _ ready
  intro b lo hi state stable
  rw [Program.stop ok.lo] at hi
  exact repeated_catches _ _ (fun _ left right =>
    ok.rejects lo (Nat.le_of_lt_succ hi) left right) stable

theorem Traversed.count (run : Traversed a h t) :
    t.heap.nodes.length = h.heap.nodes.length + a.rows*a.shape.count :=
  Repeated.growth run (fun _ _ _ row => caught_count row)

theorem Covers.control (ok : Covers a) (i : Nat) (lo : a.lo ≤ i) (hi : i ≤ a.hi) :
    helper i = some (escape i) ∧
    (i-a.lo)+1 = i+1-a.lo ∧
    (Number.ofNat (i-a.lo+1)).finiteUnits = some (false,(i-a.lo+1)*2^1074) ∧
    (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074) := by
  have small : i < 256 := Nat.lt_of_le_of_lt hi ok.hi
  have bound : i + 1 ≤ 2^53 := Nat.le_trans small (by decide)
  exact ⟨(format small).2.1,(Nat.succ_sub lo).symm,
    Number.natural_exact (Nat.le_trans (Nat.succ_le_succ (Nat.sub_le _ _)) bound),
    Number.natural_exact bound⟩

structure Exit where
  value : Datum
  index : Nat
  count : Nat
  errors : Nat
  first : Nat
  previous : Option Nat
  head : Text
  success : Option Bool
  inner : Option Nat
  lastByte : Option Text
  extra : Option Text
  deriving Repr,DecidableEq,Lean.ToExpr

def finish (a : Program) : Exit :=
  let h := escape a.hi
  match a.shape with
  | .one _ => ⟨.undef,a.hi+1,a.rows,0,0,none,h,none,none,none,none⟩
  | .missingTail n => ⟨.undef,a.hi+1,a.rows,0,0,none,h,some true,some n,none,some []⟩
  | .badByte _ _ high =>
    let stop := if high then 256 else 128
    ⟨.undef,a.hi+1,a.rows,0,0,none,h,some true,some stop,some (escape (stop-1)),none⟩

def Executes (a : Program) (h t : World) (out : Exit) :=
  Ready h ∧ Traversed a h t ∧ out = finish a

theorem success (ok : Covers a) (ready : Ready h) :
    ∃ t, Ready t ∧ Executes a h t (finish a) ∧
      t.heap.nodes.length = h.heap.nodes.length + a.rows*a.shape.count := by
  obtain ⟨t,next,run⟩ := ok.traverse ready
  exact ⟨t,next,⟨ready,run,rfl⟩,run.count⟩

theorem postcondition (ok : Executes a h t out) :
    out.value = .undef ∧ out.errors = 0 ∧ out.index = a.hi+1 ∧ out.count = a.rows ∧
    out.previous = none ∧ t.heap.nodes.length = h.heap.nodes.length + out.count*a.shape.count := by
  obtain ⟨_,run,rfl⟩ := ok
  have eq := run.count
  cases a with
  | mk mode lo hi s =>
    cases s <;> exact ⟨rfl,rfl,rfl,rfl,rfl,eq⟩

end JsProof.Test262.UriReject
