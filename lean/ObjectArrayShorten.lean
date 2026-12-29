import ObjectCountedLoopRun
import ObjectArrayIndex

/-!
A finite prefix with index i containing Number(i), an optional dense
array prototype, and a stack of recent data-property edits. There are
no numeric accessors, nonconfigurable indices or holes in the seed.
All assigned length values are integers in the array length range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Arrays.Shorten
open CountedLoop (value Increment)

structure Row where
  size : Nat
  initial : Nat
  parent : Nat
  edits : List (Nat × Option Value) := []
  deriving Repr, DecidableEq, Lean.ToExpr

def cell (n i : Nat) : Option Value := if i < n then some (value i) else none

def probe (i : Nat) (base : Option Value) : List (Nat × Option Value) → Option Value
  | [] => base
  | (k,v)::xs => if i = k then v else probe i base xs

def Row.own (r : Row) (i : Nat) := probe i (cell r.initial i) r.edits
def Row.find (r : Row) (i : Nat) := r.own i <|> cell r.parent i
def Row.read (r : Row) (i : Nat) := (r.find i).getD .undef

def Row.put (r : Row) (i : Nat) (v : Value) : Row :=
  {r with size := max r.size (i+1), edits := (i,some v)::r.edits}

def Row.erase (r : Row) (i : Nat) : Row :=
  if (r.own i).isSome then {r with edits := (i,none)::r.edits} else r

theorem Row.write (r : Row) (i : Nat) (v : Value) :
    (r.put i v).find i = some v ∧ (r.put i v).size = max r.size (i+1) := by
  refine ⟨?_,rfl⟩
  have h : (r.put i v).own i = some v := ite_eq_left rfl
  rw [find,h]
  rfl

theorem Row.delete (r : Row) (i : Nat) :
    (r.erase i).own i = none ∧ (r.erase i).find i = cell r.parent i ∧
    (r.erase i).size = r.size := by
  rw [erase]
  split
  · have h : ({r with edits := (i,none)::r.edits} : Row).own i = none := ite_eq_left rfl
    refine ⟨h,?_,rfl⟩
    rw [find,h]; rfl
  · next miss =>
    cases e : r.own i with
    | some => rw [e] at miss; exact False.elim (miss rfl)
    | none => refine ⟨rfl,?_,rfl⟩; rw [find,e]; rfl

def seed (n : Nat) : Row := ⟨n,n,0,[]⟩

/-- A local count starting at zero. A step includes the body assignment,
the exact increment, and the comparison on reaching the next header.
The first assignment overwrites the element in the literal [0]. -/
inductive Built (n : Nat) : Nat → Row → Prop where
  | start : Built n 0 (seed 1)
  | more {i r out} : Built n i r → CountedLoop.compare i n = true → Increment i → i < maxLength →
      out.size = (r.put i (value i)).size →
      (∀ j, out.own j = (r.put i (value i)).own j) → out.parent = r.parent →
      Built n (i+1) out

private theorem extend (i : Nat) :
    (seed (max 1 (i+1))).size = ((seed (max 1 i)).put i (value i)).size ∧
    ∀ j, (seed (max 1 (i+1))).own j =
      ((seed (max 1 i)).put i (value i)).own j := by
  constructor
  · change max 1 (i+1) = max (max 1 i) (i+1)
    rw [Nat.max_assoc,Nat.max_eq_right (Nat.le_succ i)]
  · intro j
    change cell (max 1 (i+1)) j = (if j = i then some (value i) else cell (max 1 i) j)
    rw [Nat.max_eq_right (Nat.le_add_left 1 i)]
    by_cases eq : j = i
    · subst j; rw [ite_eq_left rfl,cell,ite_eq_left (Nat.lt_succ_self _)]
    rw [ite_eq_right eq,cell,cell]
    rcases Nat.lt_or_ge j i with small | large
    · rw [ite_eq_left (Nat.lt_succ_of_lt small),ite_eq_left (Nat.lt_of_lt_of_le small (Nat.le_max_right ..))]
    · have gt : i < j := Nat.lt_of_le_of_ne large (Ne.symm eq)
      have le := Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_add_left 1 i) gt,large⟩
      rw [ite_eq_right (Nat.not_lt.mpr gt),ite_eq_right (Nat.not_lt.mpr le)]

theorem build {n : Nat} (bounded : n ≤ maxLength) :
    Built n n (seed (max 1 n)) ∧ CountedLoop.compare n n = false := by
  have fits : n ≤ 2^53 := Nat.le_trans bounded (by decide)
  have loop : ∀ i, i ≤ n → Built n i (seed (max 1 i)) := by
    intro i
    induction i with
    | zero => exact fun _ => .start
    | succ i ih =>
      intro lt
      have fit := Nat.le_trans (Nat.le_of_lt lt) fits
      have cmp : CountedLoop.compare i n = true := by
        rw [CountedLoop.compare,Values.Number.natural_lt fit fits,decide_eq_true (show i < n from lt)]
      exact .more (ih (Nat.le_of_lt lt)) cmp
        (CountedLoop.exact_increment (Nat.le_trans lt fits)) (Nat.lt_of_lt_of_le lt bounded)
        (extend i).1 (extend i).2 rfl
  refine ⟨loop n (Nat.le_refl _),?_⟩
  rw [CountedLoop.compare,Values.Number.natural_lt fits fits,decide_eq_false (Nat.lt_irrefl _)]

/-- ArraySetLength on a seed. Deletion of own entries does not alter
the array installed by Object.setPrototypeOf. -/
def resize (n parent size : Nat) : Row := ⟨size,min n size,parent,[]⟩

theorem kept {i n p size : Nat} (lt : i < size) :
    (resize n p size).own i = cell n i := by
  change cell (min n size) i = _
  by_cases ok : i < n
  · rw [cell,ite_eq_left (Nat.lt_min.mpr ⟨ok,lt⟩),cell,ite_eq_left ok]
  · rw [cell,ite_eq_right (fun h => ok (Nat.lt_of_lt_of_le h (Nat.min_le_left ..))),cell,ite_eq_right ok]

theorem inherited {i n p size : Nat} (ge : size ≤ i) :
    (resize n p size).own i = none ∧ (resize n p size).find i = cell p i := by
  have no : (resize n p size).own i = none :=
    ite_eq_right (Nat.not_lt.mpr (Nat.le_trans (Nat.min_le_right ..) ge))
  refine ⟨no,?_⟩
  rw [Row.find,no]
  rfl

end JsProof.Objects.Arrays.Shorten
