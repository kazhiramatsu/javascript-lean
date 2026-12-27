import Test262ForOfArraySteps

/-!
An arbitrary representable literal gives a history of all successful
body comparisons followed by a terminal pull, one visit per index,
including holes. An entry triggers three distinct body comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sparse
abbrev Log := List (List Compared)

def trace (xs : Slots) (m : Method) : Nat → Nat → Log
  | _,0 => []
  | i,n+1 => observations m i (elementAt xs i) :: trace xs m (i+1) n

inductive Walk (m : Method) (o : Objects.Object) : Nat → Log → Nat → Prop
  | stop : Pull m o i (.done,realm o) → Walk m o i [] i
  | more : Pull m o i (value,realm o) → Inspected o i m value cs →
      Walk m o (i+1) rest final → Walk m o i (cs::rest) final

theorem literal_walk {xs o i n} (literal : Literal xs o) (small : xs.length ≤ Objects.Arrays.maxLength)
    (m : Method) (bound : i + n = xs.length) :
    Walk m o i (trace xs m i n) xs.length := by
  induction n generalizing i with
  | zero =>
    change i = xs.length at bound
    subst i
    exact .stop (.endOf (Objects.Arrays.literal_length literal).1 (Nat.le_refl _))
  | succ n ih =>
    have remain : (i+1)+n = xs.length := by
      rw [Nat.add_assoc,Nat.add_comm 1]; exact bound
    have inside : i < xs.length := remain ▸ Nat.le_add_right (i+1) n
    obtain ⟨step,body⟩ := literal_step literal inside small m
    exact .more step body (ih remain)

theorem Walk.final {m o i lines n} (walk : Walk m o i lines n) :
    i + lines.length = n ∧ step m o n = some (.done,realm o) ∧
      ∀ cs ∈ lines, ∀ c ∈ cs, c.left = c.right := by
  induction walk with
  | stop last => exact ⟨rfl,last.computes,fun _ h => by cases h⟩
  | more _ body _ ih =>
    obtain ⟨count,done,valid⟩ := ih
    rw [Nat.add_assoc,Nat.add_comm 1] at count
    refine ⟨count,done,?_⟩
    intro cs mem
    cases mem with
    | head => exact body.equal_values
    | tail _ rest => exact valid cs rest

theorem trace_length {xs m i n} :
    (trace xs m i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (i := i+1))

def width : Method → Nat
  | .entries => 3
  | _ => 1

def callsIn : Log → Nat
  | [] => 0
  | line::lines => line.length + callsIn lines

theorem trace_count (xs m i n) : callsIn (trace xs m i n) = n * width m := by
  induction n generalizing i with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    rw [trace,callsIn,ih,Nat.succ_mul,Nat.add_comm _ (width m)]
    cases m <;> rfl

theorem hole_distinction {xs o i} (literal : Literal xs o) (inside : i < xs.length)
    (small : xs.length ≤ Objects.Arrays.maxLength) (hole : Objects.Arrays.slot xs i = none) :
    o.own (Objects.Assign.indexKey i) = none ∧
      Pull .direct o i (.value .undef,realm o) ∧
      Pull .keys o i (.value (number i),realm o) ∧
      Pull .entries o i (.entry (pair i .undef),realm o) := by
  have idx := Nat.lt_of_lt_of_le inside small
  have absent := Objects.Arrays.literal_slot literal i idx
  rw [hole] at absent
  have read := slot_read literal idx hole
  have len := (Objects.Arrays.literal_length literal).1
  exact ⟨absent,.element len inside rfl read,.key len inside rfl,
    .element len inside rfl read⟩

end JsProof.Test262.ForOf.Sparse
