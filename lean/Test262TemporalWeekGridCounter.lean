import Test262TemporalWeekGridStep

/-!
Prove the Number test, exact day and expected-value sums, and prefix increment. Each iteration has a fresh mutable lexical cell and assigning its successor preserves other bindings.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Source Realm Live Lookup Converted Obtained)
open Projection (Scalar)
open TemporalLex (Reader take word string endTest)
open GeneratorMeta (key V ascii)
variable {S : Type} {w u t z : World S} {i j : ObjectId} {s : Site} {r : Realm}
  {a : Row} {b : Block} {l : Loop} {p : Program} {x : Receiver} {v y : Payload}
  {strict : Bool} {k : Nat}
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalStringPrecision (Bound bound)
variable {e : Extra} {src : Source}
open TemporalBuiltin (Resolved resolved)
open CountedLoop (value Increment exact_increment)
open TopLevel (Env)

def plus (a b : Nat) :=
  ∃ x y, (Number.ofNat a).finiteUnits = some (false,x) ∧
    (Number.ofNat b).finiteUnits = some (false,y) ∧
    (Number.ofNat (a+b)).finiteUnits = some (false,x+y)

theorem exact_sum {a b : Nat} (small : a + b ≤ 2^53) : plus a b := by
  refine ⟨_,_,Number.natural_exact (Nat.le_trans (Nat.le_add_right a b) small),
    Number.natural_exact (Nat.le_trans (Nat.le_add_left b a) small),?_⟩
  rw [Number.natural_exact small,Nat.add_mul]

def Computes (k : Nat) (q : Quantity) :=
  match q with
  | .constant n => (Number.ofNat n).finiteUnits = some (false,n*2^1074)
  | .index n => plus n k

def leq (k last : Nat) := (Number.ofNat k).le (.ofNat last)

def fresh (strict : Bool) (k : Nat) :=
  ∀ g : Object, ∃ a b : Env,
    (Env.mk g []).declare (.script strict) (key "i") .mutable = some a ∧
    a.initialize (key "i") (value k) = some b ∧
    b.read (.script strict) (key "i") = some (value k)

theorem enterCounter (strict : Bool) (k : Nat) : fresh strict k := by
  intro g
  exact ⟨_,_,rfl,TopLevel.initialize_head _ _ _ _,TopLevel.read_head _ _ _ _⟩

def advance (strict : Bool) (k : Nat) :=
  Increment k ∧ ∀ g : Env, ∃ t : Env,
    (g.push (key "i") ⟨some (value k),true⟩).assign (.script strict)
      (key "i") (value (k+1)) = some t ∧
    t.read (.script strict) (key "i") = some (value (k+1)) ∧
    ∀ q, key "i" ≠ q → t.read (.script strict) q = g.read (.script strict) q

theorem advanceCounter (s : Bool) (small : k+1 ≤ 2^53) : advance s k := by
  refine ⟨exact_increment small,fun g => ⟨_,TopLevel.assign_head _ _ _ _ _,
    TopLevel.read_head _ _ _ _,?_⟩⟩
  intro q other
  rw [TopLevel.read_other _ _ other,TopLevel.read_other _ _ other]

structure Counter (strict : Bool) (l : Loop) (k : Nat) : Prop where
  bound : leq k l.last = true
  read : fresh strict k
  shifted : plus l.extra k
  expected : Computes k l.expect
  next : advance strict k

theorem counter (strict : Bool) (ok : CheckedLoop s l) (lt : k ≤ l.last) : Counter strict l k := by
  have small := Nat.le_trans (Nat.succ_le_succ lt) ok.limit
  refine ⟨?_,enterCounter _ _,exact_sum (Nat.le_trans (Nat.add_le_add_left lt _) ok.day),
    ?_,advanceCounter _ small⟩
  · have h := Nat.le_trans (Nat.le_succ _) ok.limit
    rw [leq,Number.natural_le (Nat.le_trans lt h) h]
    exact decide_eq_true lt
  · have bound := ok.result
    cases q : l.expect <;> rw [q] at bound
    · exact Number.natural_exact bound
    · exact exact_sum (Nat.le_trans (Nat.add_le_add_left lt _) bound)

theorem exits (ok : CheckedLoop s l) : leq (l.last+1) l.last = false := by
  rw [leq,Number.natural_le ok.limit (Nat.le_trans (Nat.le_succ _) ok.limit)]
  exact decide_eq_false (Nat.not_succ_le_self _)

end JsProof.Test262.TemporalWeekGrid
