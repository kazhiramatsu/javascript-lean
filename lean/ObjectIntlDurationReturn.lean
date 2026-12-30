import ObjectIntlDurationBounds
import ObjectIntlDurationInput

/-!
Only string result type and RangeError are observable here. A formatter continuation returns some String for a valid Duration Record. All rendering choices are universally quantified. An invalid duration cannot reach that continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration
open Values (Number Text)
open JsProof.Test262.NumberOps (numerator Exact)
open Digits.Access (Entries)

theorem opposite {x : Number} {z : Int} (value : Exact (.number x) z) :
    Exact (.number x.negate) (-z) := by
  have neg : numerator (.number x.negate) = (numerator (.number x)).map (fun n => -n) := by
    cases x with
    | nan => rfl
    | signed sign m =>
      simp only [numerator,Number.negate,Number.finiteUnits]
      split
      · cases sign with
        | false => rfl
        | true =>
          change some (Int.ofNat (Values.Binary64.units m.val)) =
            some (-(-Int.ofNat (Values.Binary64.units m.val)))
          rw [Int.neg_neg]
      · rfl
  rw [Exact,neg,value,Int.neg_mul]
  rfl

abbrev Output := {s : Text // Text.Representable s}
abbrev Render := Record → Output

def run (render : Render) (entries : Entries) : Option (Except Fault Text) := do
  let report ← evaluate entries
  match report.result with
  | .error reason => return .error reason.fault
  | .ok d => return .ok (render d).val

def returns (render : Render) (expect : Bool) (d : Record) : Except Fault Text :=
  if expect then .ok (render d).val else .error .rangeError

structure Call (h : Store) (entries : Entries) (d : Record) (expect : Bool) : Prop where
  checked : Reached h entries ⟨order,finish d true⟩
  valid : d.valid = expect
  effect : ∀ render, run render entries = some (returns render expect d)

theorem called {h : Store} (root : h.node 0 = some {}) {entries d}
    (eq : evaluate entries = some ⟨order,finish d true⟩) {expect} (status : d.valid = expect) :
    Call h entries d expect := by
  refine ⟨reached eq root,status,?_⟩
  intro render
  rw [run,eq]
  dsimp only [Bind.bind,Option.bind]
  rw [finish,status]
  cases expect <;> rfl

theorem singleCall {h : Store} (root : h.node 0 = some {}) (k : Axis) {x : Number} {z : Int}
    (value : Exact (.number x) z) {expect} (bound : k.below z.natAbs = expect) :
    Call h (single k x) (k.put {} z) expect :=
  called root (onlyOne k value) ((k.classified z).trans bound)

end JsProof.Objects.Intl.Duration
