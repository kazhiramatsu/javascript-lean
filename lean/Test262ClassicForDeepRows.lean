import Test262ClassicForLabelExact

/-!
The pure table for an arbitrary nest of inclusive zero-based loops.
Every generated row has one code-unit digit per active binding and a
line feed. The grammar admits binary coordinate values only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForDeep
open ClassicFor (Execution Final)
open ClassicForLabel (Counter Span Falling scan)
open ForOf (Exit Scalar)
open JsProof.Values (Text)

abbrev Row := List Nat
abbrev Rows := List Row

inductive Bound where
  | root (value : Nat)
  | ancestor (slot : Nat)
  deriving Lean.ToExpr, DecidableEq

/-- Only an active outer coordinate can supply an index. -/
def lookup : Row → Nat → Option Nat
  | [],_ => none
  | i::_,0 => some i
  | _::rest,k+1 => lookup rest k

def Bound.read (path : Row) : Bound → Option Nat
  | .root n => some n
  | .ancestor k => lookup path k

def Bound.valid (depth : Nat) : Bound → Bool
  | .root n => decide (n ≤ 1)
  | .ancestor k => decide (k < depth)

def available : Nat → List Bound → Bool
  | _,[] => true
  | d,b::bs => b.valid d && available (d+1) bs

def Binary (path : Row) := ∀ x ∈ path, x ≤ 1

theorem lookup_inside {path : Row} {k} (bound : k < path.length) :
    ∃ n ∈ path, lookup path k = some n := by
  induction path generalizing k with
  | nil => exact absurd bound (Nat.not_lt_zero _)
  | cons i is ih =>
    cases k with
    | zero => exact ⟨_,.head _,rfl⟩
    | succ k =>
      obtain ⟨n,mem,ok⟩ := ih (Nat.lt_of_succ_lt_succ bound)
      exact ⟨_,.tail _ mem,ok⟩

theorem read_inside {path : Row} {b : Bound} (small : Binary path) (bound : b.valid path.length = true) :
    ∃ n, b.read path = some n ∧ n ≤ 1 := by
  cases b with
  | root n => exact ⟨n,rfl,of_decide_eq_true bound⟩
  | ancestor k =>
    obtain ⟨n,mem,ok⟩ := lookup_inside (path := path) (k := k) (of_decide_eq_true bound)
    exact ⟨n,ok,small n mem⟩

def Band (f : Nat → Rows) : Nat → Nat → Rows
  | _,0 => []
  | i,n+1 => f i ++ Band f (i+1) n

def width (b : Bound) (path : Row) := (b.read path).getD 0 + 1

def rows : List Bound → Row → Rows
  | [],path => [path]
  | b::bs,path => Band (fun i => rows bs (path ++ [i])) 0 (width b path)

def line : Row → Text
  | [] => [10]
  | x::xs => (48+x)::line xs

def text : Rows → Text
  | [] => []
  | x::xs => line x ++ text xs

theorem text_append (xs ys : Rows) : text (xs ++ ys) = text xs ++ text ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,text,text,ih,List.append_assoc]

theorem member_band {f i n r} (mem : r ∈ Band f i n) :
    ∃ j, i ≤ j ∧ j < i+n ∧ r ∈ f j := by
  induction n generalizing i with
  | zero => cases mem
  | succ n ih =>
    rw [Band,List.mem_append] at mem
    rcases mem with here | tail
    · exact ⟨i,Nat.le_refl _,Nat.lt_succ_of_le (Nat.le_add_right _ _),here⟩
    · obtain ⟨j,lo,hi,h⟩ := ih tail
      rw [Nat.succ_add] at hi
      exact ⟨j,Nat.le_of_succ_le lo,hi,h⟩

theorem child_binary {path : Row} (small : Binary path) {n : Nat} (ok : n ≤ 1) :
    Binary (path ++ [n]) := by
  intro i mem
  rw [List.mem_append,List.mem_singleton] at mem
  exact mem.elim (small i) (fun eq => eq.symm ▸ ok)

theorem dimensions {path : Row} {bs r} (small : Binary path)
    (ok : available path.length bs = true) (mem : r ∈ rows bs path) :
    Binary r ∧ r.length = path.length + bs.length := by
  induction bs generalizing path with
  | nil =>
    rw [rows,List.mem_singleton] at mem
    subst r
    exact ⟨small,rfl⟩
  | cons b bs ih =>
    rw [available,Bool.and_eq_true] at ok
    obtain ⟨n,found,valid⟩ := read_inside small ok.1
    rw [rows] at mem
    obtain ⟨k,_,lt,member⟩ := member_band mem
    rw [Nat.zero_add,width,found] at lt
    have next := child_binary small (Nat.le_trans (Nat.le_of_lt_succ lt) valid)
    have supported : available (path ++ [k]).length bs = true := by
      rw [List.length_append]; exact ok.2
    obtain ⟨a,d⟩ := ih next supported member
    rw [List.length_append,List.length_singleton,Nat.succ_add] at d
    exact ⟨a,d⟩

end JsProof.Test262.ClassicForDeep
