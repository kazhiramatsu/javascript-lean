import Test262ForOfArrayRealm

/-!
The key path uses length only. Values and entries perform Get and
propagate a getter exception before evaluating the loop body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sparse
open JsProof.Objects.Assign (indexKey lengthKey)

inductive Method where
  | direct | iterator | keys | entries
  deriving Lean.ToExpr

def Method.key : Method → Bool
  | .keys => true
  | _ => false

def pair (i : Nat) (v : Atom) :=
  Objects.Arrays.build (some 1) 2 [some (number i),some v]

theorem pair_fields (i : Nat) (v : Atom) :
    (pair i v).own (indexKey 0) = some (.fresh (number i)) ∧
    (pair i v).own (indexKey 1) = some (.fresh v) ∧
    (pair i v).own lengthKey = some (Objects.Arrays.lengthDesc 2 true) := ⟨rfl,rfl,rfl⟩

inductive Result where
  | done
  | value (v : Atom)
  | entry (pair : Objects.Object)
  | raised (error : Atom)
  | typeError

def item (m : Method) (i : Nat) (v : Atom) : Result :=
  match m with
  | .keys => .value (number i)
  | .direct | .iterator => .value v
  | .entries => .entry (pair i v)

def finish (m : Method) (i : Nat) : Objects.Outcome (List Getter) Atom → Result × Store
  | (.normal v,h) => (item m i v,h)
  | (.throwValue e,h) => (.raised e,h)
  | (.typeError,h) => (.typeError,h)

def step (m : Method) (o : Objects.Object) (i : Nat) : Option (Result × Store) := do
  let len ← Objects.Arrays.lengthOf o
  if i < len.1 then
    if m.key then pure (.value (number i),realm o)
    else
      (Objects.get calls (realm o) 0 (indexKey i) receiver 3).map (finish m i)
  else pure (.done,realm o)

inductive Pull (m : Method) (o : Objects.Object) (i : Nat) : Result × Store → Prop
  | endOf : Objects.Arrays.lengthOf o = some (n,w) → n ≤ i →
      Pull m o i (.done,realm o)
  | key : Objects.Arrays.lengthOf o = some (n,w) → i < n → m.key = true →
      Pull m o i (.value (number i),realm o)
  | element : Objects.Arrays.lengthOf o = some (n,w) → i < n → m.key = false →
      Read o i out → Pull m o i (finish m i out)

theorem Pull.computes {m o i out} (h : Pull m o i out) : step m o i = some out := by
  cases h with
  | endOf len ended =>
    unfold step
    rw [len]
    change (if _ then _ else _) = _
    rw [ite_eq_right (Nat.not_lt_of_ge ended)]
    rfl
  | key len enough method =>
    unfold step
    rw [len]
    change (if _ then _ else _) = _
    rw [ite_eq_left enough,method]
    rfl
  | element len enough method read =>
    unfold step
    rw [len]
    change (if _ then _ else _) = _
    rw [ite_eq_left enough,method,read_executable read]
    rfl

theorem Pull.unique {m o i a b} (one : Pull m o i a) (two : Pull m o i b) :
    a = b := Option.some.inj (one.computes.symm.trans two.computes)

theorem key_skips {o i n w} (len : Objects.Arrays.lengthOf o = some (n,w))
    (inside : i < n) : Pull .keys o i (.value (number i),realm o) :=
  .key len inside rfl

theorem getter_difference {o} (ok : install = some o) :
    Pull .direct o 0 (.raised error,failure o) ∧
    Pull .iterator o 0 (.raised error,failure o) ∧
    Pull .entries o 0 (.raised error,failure o) ∧
    Pull .keys o 0 (.value (number 0),realm o) := by
  obtain ⟨len,_,read⟩ := installed ok
  exact ⟨.element len (by decide) rfl read,.element len (by decide) rfl read,
    .element len (by decide) rfl read,.key len (by decide) rfl⟩

end JsProof.Test262.ForOf.Sparse
