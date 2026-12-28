import Test262IteratorCellsConstruct

/-!
Observation of an absent property uses ordinary Get. A fresh
destination is also checked for own data cells before mapping.
The array-like source bound and loop bound are independently
resolved. SameValue compares NaN and signed zero correctly.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (small equal expected instanceOf)
open IteratorCopy.Read (endObject)
open IteratorMap.Read (copy aliasName)

def everyIndex (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => everyIndex p n && p n

theorem everyIndex_ok {p : Nat → Bool} {n : Nat} (ok : everyIndex p n = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i lt;exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [everyIndex,Bool.and_eq_true] at ok
    intro i lt
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
    | inl before => exact ih ok.1 i before
    | inr last => cases last;exact ok.2

def equalRead (h : Memory) (i j n : Nat) : Bool :=
  match Indexed.read h i (indexKey n) with
  | none => false
  | some v => decide (Indexed.read h j (indexKey n) = some v)

def loop (h : Memory) (i j bound : Nat) : Bool :=
  match Indexed.size h bound with
  | none => false
  | some n => decide (n ≤ 16) && everyIndex (equalRead h i j) n

def sameAt (h : Memory) (i : Nat) (a : Observation) : Bool :=
  decide (Indexed.read h i (indexKey a.1) = some (.primitive a.2))

def sameLength (h : Memory) (i : Nat) (d : Datum) : Bool :=
  decide (Indexed.read h i lengthKey = some (.primitive d))

def belongs (h : Memory) (i : Nat) : Bool :=
  match Indexed.read h Id.arrayCtor (key "prototype") with
  | some (.object proto) => decide (Lineage.contains h i proto = some true)
  | _ => false

def observed (h : Memory) (i : Nat) (s : Source) (len : Datum)
    (entries : List Observation) : Bool :=
  sameLength h i len && entries.all (sameAt h i) &&
    match s with
    | .array _ => i != Id.source && belongs h i
    | _ => true

def atLength (h : Memory) (i n : Nat) (xs : Elements) : Bool :=
  let (j,t) := h.allocate (literal xs)
  sameLength h i (.number (.ofNat n)) && (decide (n = xs.length) && loop t i j i)

def filled (h : Memory) (i n : Nat) : Bool :=
  match h.node i with
  | none => false
  | some o => everyIndex (fun k => decide (o.own (indexKey k) = some (.fresh .undef))) n

def normalize (h : Memory) (i : Nat) (p : Program) : Bool :=
  match p with
  | .direct s len xs => observed h i s len xs
  | .delete .. => loop h i Id.expected Id.expected
  | .boxed _ n _ kind =>
    decide (kind = Assignments.ascii "object" ∧
      h.extra.wrapped = some (i,ArrayFrom.index n)) && loop h i Id.control i
  | .missing n xs .. => atLength h i n xs && filled h i n
  | .failed _ => false

variable {h : Memory} {i j n bound : Nat} {s : Source} {len : Datum}
  {entries : List Observation}

theorem matched (ok : equalRead h i j n = true) (call : Calls State) :
    ∃ v, Get call h i (indexKey n) (.object i) h.nodes.length (.normal v,h) ∧
      Get call h j (indexKey n) (.object j) h.nodes.length (.normal v,h) := by
  rw [equalRead] at ok
  cases read : Indexed.read h i (indexKey n) with
  | none => rw [read] at ok;cases ok
  | some v =>
    rw [read] at ok
    exact ⟨v,Indexed.get_data read call,Indexed.get_data (of_decide_eq_true ok) call⟩

theorem comparisons (ok : loop h i j bound = true) :
    ∃ count, Indexed.size h bound = some count ∧ count ≤ 16 ∧
      ∀ n, n < count → equalRead h i j n = true := by
  rw [loop] at ok
  cases size : Indexed.size h bound with
  | none => rw [size] at ok;cases ok
  | some count =>
    rw [size] at ok
    dsimp only at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨small,all⟩ := ok
    exact ⟨count,rfl,of_decide_eq_true small,everyIndex_ok all⟩

theorem membership (ok : belongs h i = true) :
    ∃ proto, Indexed.read h Id.arrayCtor (key "prototype") = some (.object proto) ∧
      Objects.Reach h i proto := by
  rw [belongs] at ok
  cases read : Indexed.read h Id.arrayCtor (key "prototype") with
  | none => rw [read] at ok;cases ok
  | some val =>
    cases val with
    | object proto =>
      rw [read] at ok
      exact ⟨proto,rfl,(Lineage.contains_iff (of_decide_eq_true ok)).mp rfl⟩
    | _ => rw [read] at ok;cases ok

theorem observations (ok : observed h i s len entries = true) :
    Indexed.read h i lengthKey = some (.primitive len) ∧
    ∀ a ∈ entries, Indexed.read h i (indexKey a.1) = some (.primitive a.2) := by
  unfold observed at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Values.checked_all] at ok
  obtain ⟨⟨length,values⟩,_⟩ := ok
  exact ⟨of_decide_eq_true length,fun a mem =>
    of_decide_eq_true (values a mem)⟩

theorem dense (ok : filled h i n = true) :
    ∃ o, h.node i = some o ∧ ∀ k, k < n → o.own (indexKey k) = some (.fresh .undef) := by
  rw [filled] at ok
  cases found : h.node i with
  | none => rw [found] at ok;cases ok
  | some o =>
    rw [found] at ok
    dsimp only at ok
    exact ⟨o,rfl,fun _ lt =>
      of_decide_eq_true (everyIndex_ok ok _ lt)⟩
end JsProof.Test262.IteratorCells
