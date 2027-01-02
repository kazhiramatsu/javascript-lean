import FlowForOfArrayInspect

/-!
Use the literal length to drive actual pull and comparison instructions,
then require one final done result. This length is independent of the
requested assertion count. The final heap and entire comparison stream
are uniquely determined on every representable literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfArrayComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ForOf.Sparse (Slots Atom Method Store Compared Inspected realm calls receiver number Log Walk)
open Objects.Assign (indexKey lengthKey)
open AnnexIteration (pull pull_iff)
variable {xs : Slots} {o : Objects.Object} {m : Method} {i n : Nat} {r : ForOf.Sparse.Result}
  {lines : Log} {line : List Compared} {s t : Store}
open ForOf.Sparse (Literal width callsIn failure access)

def walk (m : Method) (o : Objects.Object) : Nat → Nat → Code Store Log
  | i,0 => (pull m o i).bind fun
    | .done => .done []
    | _ => .blocked "missing terminal pull"
  | i,n+1 => (pull m o i).bind fun item =>
      (inspect i m item).bind fun line =>
      (walk m o (i+1) n).bind fun rest => .done (line::rest)

theorem walk_of_steps (steps : Walk m o i lines n) :
    Trace (walk m o i lines.length) (realm o) lines (realm o) := by
  induction steps with
  | stop last => exact bind_iff.mpr ⟨.done,_,pull_iff.mpr last,done_iff.mpr ⟨rfl,rfl⟩⟩
  | more got body rest ih =>
    exact bind_iff.mpr ⟨_,_,pull_iff.mpr got,bind_iff.mpr ⟨_,_,inspected body,
      bind_iff.mpr ⟨_,_,ih,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩

theorem canonical (lit : Literal xs o) (small : xs.length ≤ Objects.Arrays.maxLength)
    (bound : i+n = xs.length) (m : Method) :
    Trace (walk m o i n) (realm o) (ForOf.Sparse.trace xs m i n) (realm o) := by
  have tr := walk_of_steps (ForOf.Sparse.literal_walk lit small m bound)
  rw [ForOf.Sparse.trace_length] at tr
  exact tr

theorem walk_iff (lit : Literal xs o) (small : xs.length ≤ Objects.Arrays.maxLength)
    (bound : i+n = xs.length) :
    Trace (walk m o i n) (realm o) lines t ↔
      Walk m o i lines xs.length ∧ t = realm o := by
  constructor
  · intro tr
    obtain ⟨eq,rfl⟩ := unique tr (canonical lit small bound m)
    exact ⟨eq.symm ▸ ForOf.Sparse.literal_walk lit small m bound,rfl⟩
  · rintro ⟨steps,rfl⟩
    have length := Nat.add_left_cancel (steps.final.1.trans bound.symm)
    exact length ▸ walk_of_steps steps

def create (xs : Slots) : Code Unit Objects.Object := SparseArray.literal (some 1) xs

theorem create_iff : Trace (create xs) () o () ↔ Literal xs o :=
  SparseArray.literal_iff.trans (and_iff_left rfl)

theorem size (got : Trace (create xs) () o ()) :
    xs.length ≤ Objects.Arrays.maxLength := by
  have eq := create_iff.mp got
  rw [Literal,Objects.Arrays.literal] at eq
  by_cases fits : xs.length ≤ Objects.Arrays.maxLength
  · exact fits
  · rw [ite_eq_right fits] at eq;cases eq

theorem hole (got : Trace (create xs) () o ()) (inside : i < xs.length)
    (absent : Objects.Arrays.slot xs i = none) :
    o.own (indexKey i) = none ∧
      Trace (pull .direct o i) (realm o) (.value .undef) (realm o) ∧
      Trace (pull .keys o i) (realm o) (.value (number i)) (realm o) ∧
      Trace (pull .entries o i) (realm o) (.entry (ForOf.Sparse.pair i .undef)) (realm o) := by
  obtain ⟨no,element,key,entry⟩ :=
    ForOf.Sparse.hole_distinction (create_iff.mp got) inside (size got) absent
  exact ⟨no,pull_iff.mpr element,pull_iff.mpr key,pull_iff.mpr entry⟩

end JsProof.Test262.ForOfArrayComposition
