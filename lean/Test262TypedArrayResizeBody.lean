import Test262TypedArrayResizeEntry
import Test262TypedArrayResizeBytes

/-! Live calls over fresh zero blocks, projected to abrupt completion,
callback count, writes to the receiver, and separate result allocations.
Only a discarded expression statement can use this projection. The
callback bodies have no free variables and return falsy primitives. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayResize
open Objects TypedArrays TypedArrayStates

inductive Mutation where
  | none | all | reverse
  deriving Repr, DecidableEq, Lean.ToExpr

def Mutation.targets (n : Nat) : Mutation → List Nat
  | .none => []
  | .all => List.range n
  | .reverse => (List.range (n/2)).flatMap fun i => [i,n-1-i]

private theorem inRange {i n : Nat} (hit : i ∈ List.range n) : i < n := by
  induction n with
  | zero => cases hit
  | succ n ih =>
    rw [List.range_succ,List.mem_append,List.mem_singleton] at hit
    cases hit with
    | inl old => exact Nat.lt_succ_of_lt (ih old)
    | inr last => rw [last];exact Nat.lt_succ_self _

private theorem inPairs {f : Nat → List Nat} {is : List Nat} {i : Nat}
    (hit : i ∈ is.flatMap f) : ∃ j ∈ is, i ∈ f j := by
  induction is with
  | nil => cases hit
  | cons j js ih =>
    rw [List.flatMap_cons,List.mem_append] at hit
    cases hit with
    | inl here => exact ⟨j,.head _,here⟩
    | inr later =>
      obtain ⟨x,inside,atX⟩ := ih later
      exact ⟨x,.tail _ inside,atX⟩

theorem Mutation.valid {n i : Nat} {m : Mutation} (hit : i ∈ m.targets n) : i < n := by
  cases m with
  | none => cases hit
  | all => exact inRange hit
  | reverse =>
    obtain ⟨j,inHalf,atIndex⟩ := inPairs hit
    have half := Nat.div_mul_le_self n 2
    rw [Nat.mul_two] at half
    have low := Nat.lt_of_lt_of_le (inRange inHalf)
      (Nat.le_trans (Nat.le_add_right _ _) half)
    rw [List.mem_cons,List.mem_singleton] at atIndex
    cases atIndex with
    | inl eq => exact eq.symm ▸ low
    | inr eq =>
      have pos := Nat.lt_of_le_of_lt (Nat.zero_le j) low
      rw [eq]
      exact Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.sub_lt pos (by decide))

inductive Fresh where
  | none | iterator
  | zeros (count : Nat)
  | nan (count : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Effects where
  callbacks : Nat := 0
  mutation : Mutation := .none
  fresh : Fresh := .none
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Outcome where
  | normal (effects : Effects)
  | bounds | conversion | emptyFold
  deriving Repr, DecidableEq, Lean.ToExpr

def Outcome.normalExit : Outcome → Bool
  | .normal _ => true
  | _ => false

def Outcome.writes : Outcome → Mutation
  | .normal work => work.mutation
  | _ => .none

def Answer.value : Answer → Objects.Value
  | .empty => .primitive .undef
  | .zero => .primitive (.number .posZero)
  | .bigZero => .primitive (.big 0)

theorem falsy (answer : Answer) : ArrayCallback.truth answer.value = false := by
  cases answer <;> rfl

def mapped (k : Element) (n : Nat) (answer : Answer) : Outcome :=
  if n = 0 then .normal {fresh := .zeros 0}
  else if (format k).big != (answer == .bigZero) then .conversion
  else
    let fresh := if (format k).floating && answer == .empty then Fresh.nan n else .zeros n
    .normal {callbacks := n,fresh := fresh}

def filled (k : Element) (big : Bool) : Outcome :=
  if (format k).big = big then .normal {mutation := .all} else .conversion

-- The aggregate callback counts follow from the falsy-result lemma.
-- every stops on its first invocation. Other predicates exhaust the view.
-- Both folds consume one accumulator element before the first callback.
def body (k : Element) (n : Nat) (c : Call) : Outcome :=
  match c.op with
  | .copyWithin | .sort => .normal {mutation := .all}
  | .reverse => .normal {mutation := .reverse}
  | .filter => .normal {callbacks := n,fresh := .zeros 0}
  | .slice => .normal {fresh := .zeros n}
  | .entries | .keys | .values => .normal {fresh := .iterator}
  | .every => .normal {callbacks := min n 1}
  | .find | .findIndex | .findLast | .findLastIndex | .someMatch | .forEach =>
    .normal {callbacks := n}
  | .reduce | .reduceRight =>
    if n = 0 then .emptyFold else .normal {callbacks := n-1}
  | .map =>
    match c.args with
    | .callback a => mapped k n a
    | _ => .conversion
  | .fill => filled k (c.args == .bigZero)
  | .elementAt | .includes | .indexOf | .join | .lastIndexOf | .toLocaleString => .normal {}

theorem bigint_map {k : Element} {n : Nat} (big : (format k).big = true) (pos : 0 < n) :
    body k n ⟨.map,.callback .empty⟩ = .conversion ∧
    body k n ⟨.map,.callback .bigZero⟩ = .normal ⟨n,.none,.zeros n⟩ := by
  change mapped k n .empty = _ ∧ mapped k n .bigZero = _
  rw [mapped,mapped,ite_eq_right (Nat.ne_of_gt pos),ite_eq_right (Nat.ne_of_gt pos),big]
  cases (format k).floating <;> exact ⟨rfl,rfl⟩

theorem fill_check (k : Element) (n : Nat) :
    body k n ⟨.fill,.zero⟩ = (if (format k).big then .conversion else .normal ⟨0,.all,.none⟩) ∧
    body k n ⟨.fill,.bigZero⟩ = (if (format k).big then .normal ⟨0,.all,.none⟩ else .conversion) := by
  cases k <;> exact ⟨rfl,rfl⟩

theorem callback_identity (s : Setup) (k : Element) (n : Nat) (answer : Answer) :
    ((s.layout k).store (.live n)).callable (.object callbackId) = true ∧
    (Args.callback answer).values = [.object callbackId] := ⟨rfl,rfl⟩

def applied (s : Setup) (k : Element) (n : Nat) (c : Call) : Outcome :=
  if s.endByte k ≤ n then body k s.count c else .bounds

inductive Application (s : Setup) (k : Element) (n : Nat) (c : Call) : Outcome → Prop where
  | live : (s.layout k).view.Fits n → Enters (s.layout k) n c none →
      Application s k n c (body k s.count c)
  | abrupt : Invalid (s.layout k) (.live n) →
      Enters (s.layout k) n c (some (.fail .bounds)) → Application s k n c .bounds

theorem applied_iff {s : Setup} {k : Element} {n : Nat} {c : Call} {result : Outcome}
    (allowed : c.supported = true) : applied s k n c = result ↔ Application s k n c result := by
  rw [applied]
  constructor
  · intro eq
    split at eq
    · rename_i fits
      cases eq
      exact .live ((geometry ..).mpr fits) (inside allowed fits)
    · rename_i bad
      cases eq
      have short := Nat.lt_of_not_ge bad
      exact .abrupt ((out_iff ..).mpr short) (outside allowed short)
  · intro done
    cases done with
    | live fits _ => exact ite_eq_left ((geometry ..).mp fits)
    | abrupt bad _ => exact ite_eq_right (Nat.not_le_of_gt ((out_iff ..).mp bad))

end JsProof.Test262.TypedArrayResize
