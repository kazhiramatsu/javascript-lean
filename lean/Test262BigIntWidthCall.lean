import Test262BigIntWidthCast
import Test262BigIntWidthTable

/-! Coercion order is strict. Conversion of the second operand starts
in the state left by the first. Abrupt completion of either conversion
returns that conversion's state. No short circuit on zero bits. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntWidth
open Objects

structure Call where
  kind : Kind
  bits : Input
  bigint : Input
  deriving Repr, Lean.ToExpr

inductive Result where
  | value (z : Int)
  | error (e : Fault)
  deriving Repr, DecidableEq, Lean.ToExpr

def execute (trim : Kind → Nat → Int → Option Int)
    (p : Call) (i : Nat) : Option (Result × Nat) := do
  let left ← prepare i p.bits
  match ← asIndex left.result with
  | .error fault => return (.error fault,left.count)
  | .ok b =>
    let right ← prepare left.count p.bigint
    match ← asInteger right.result with
    | .error fault => return (.error fault,right.count)
    | .ok z => return (.value (← trim p.kind b z),right.count)

abbrev evaluate := execute truncated
abbrev reference := execute (fun k n z => some (reduce k n z))

inductive Invoked (p : Call) (i : Nat) : Result → Nat → Prop where
  | indexError {left : Raw} : Prepared i p.bits left → asIndex left.result = some (.error e) →
      Invoked p i (.error e) left.count
  | coercionError {left right : Raw} :
      Prepared i p.bits left → asIndex left.result = some (.ok b) →
      Prepared left.count p.bigint right → asInteger right.result = some (.error e) →
      Invoked p i (.error e) right.count
  | success {left right : Raw} :
      Prepared i p.bits left → asIndex left.result = some (.ok b) →
      Prepared left.count p.bigint right → asInteger right.result = some (.ok z) →
      Invoked p i (.value (reduce p.kind b z)) right.count

variable {p : Call} {i : Nat} {raw l r : Raw} {trim : Kind → Nat → Int → Option Int}

theorem index_error (left : Prepared i p.bits raw) (bad : asIndex raw.result = some (.error e)) :
    execute trim p i = some (.error e,raw.count) := by
  rw [execute,prepare_iff.mpr left]
  dsimp only [Bind.bind,Option.bind]
  rw [bad];rfl

def finish (trim : Kind → Nat → Int → Option Int)
    (kind : Kind) (b count : Nat) : Output Int → Option (Result × Nat)
  | .error e => some (.error e,count)
  | .ok z => (trim kind b z).map fun n => (.value n,count)

theorem after_index (left : Prepared i p.bits l) (bits : asIndex l.result = some (.ok b))
    (right : Prepared l.count p.bigint r) (value : asInteger r.result = some out) :
    execute trim p i = finish trim p.kind b r.count out := by
  rw [execute,prepare_iff.mpr left]
  dsimp only [Bind.bind,Option.bind]
  rw [bits]
  dsimp only
  rw [prepare_iff.mpr right]
  dsimp only
  rw [value]
  cases out with
  | error => rfl
  | ok z => dsimp only [finish];cases trim p.kind b z <;> rfl

theorem zero_still_converts (left : Prepared i p.bits l) (bits : asIndex l.result = some (.ok 0))
    (right : Prepared l.count p.bigint r) (bad : asInteger r.result = some (.error e)) :
    evaluate p i = some (.error e,r.count) := after_index left bits right bad

theorem invocation (sound : ∀ k n z w, trim k n z = some w → reduce k n z = w)
    (ok : execute trim p i = some (v,j)) : Invoked p i v j := by
  obtain ⟨l,prepareLeft,next⟩ := Assign.bind_some_iff.mp ok
  have left := prepare_iff.mp prepareLeft
  obtain ⟨e,bits,next⟩ := Assign.bind_some_iff.mp next
  cases e with
  | error => cases next;exact .indexError left bits
  | ok b =>
    obtain ⟨r,prepareRight,next⟩ := Assign.bind_some_iff.mp next
    have right := prepare_iff.mp prepareRight
    obtain ⟨d,value,last⟩ := Assign.bind_some_iff.mp next
    cases d with
    | error => cases last;exact .coercionError left bits right value
    | ok z =>
      obtain ⟨_,cut,done⟩ := Assign.bind_some_iff.mp last
      cases done
      rw [← sound _ _ _ _ cut]
      exact .success left bits right value

theorem evaluate_sound (ok : evaluate p i = some (v,j)) : Invoked p i v j :=
  invocation (fun _ _ _ _ => truncated_eq) ok

theorem reference_iff : reference p i = some (v,j) ↔ Invoked p i v j := by
  constructor
  · exact invocation (fun _ _ _ _ => Option.some.inj)
  · intro done
    cases done with
    | indexError left bad => exact index_error left bad
    | coercionError left bits right bad => exact after_index left bits right bad
    | success left bits right value => exact after_index left bits right value

theorem Invoked.deterministic (first : Invoked p i v j) (second : Invoked p i w k) :
    v = w ∧ j = k := by
  have eq := Option.some.inj ((reference_iff.mpr first).symm.trans (reference_iff.mpr second))
  cases eq;exact ⟨rfl,rfl⟩

end JsProof.Test262.BigIntWidth
