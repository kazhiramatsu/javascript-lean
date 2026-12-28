import Test262RegExpArrowTerm

/-! The only mutable outer variable is a Number counter, initialized
at positive zero. Postfix checks observe the old value. The next
instruction sees the incremented captured binding. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrow
open Objects
open Values (Datum)
open StringScripts (World)
open RegExpClosures (increment incremented localVar)

def number (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def counter (h : World) (name : String) : Option Nat := do
  let .primitive (.number v) ← localVar h name | none
  let .natural n := ArraySearch.truncate v | none
  if v = .ofNat n ∧ n ≤ ArraySearch.limit then some n else none

theorem counted (ok : counter h name = some n) :
    localVar h name = some (number n) ∧ n ≤ ArraySearch.limit := by
  obtain ⟨v,found,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    split at rest
    next =>
      split at rest
      next same => cases rest;rw [same.1] at found;exact ⟨found,same.2⟩
      next => cases rest
    next => cases rest
  next => cases rest

inductive Statement where
  | compare (term : Term) (expected : Datum)
  | increase (previous : Option Nat)
  deriving Lean.ToExpr

def test (name : String) (as : Args) (h : World) : Statement → Option World
  | .compare term expected => do
    let (v,t) ← read as h term
    if v = .primitive expected then some t else none
  | .increase wanted => do
    let n ← counter h name
    let t ← increment h name
    if wanted = none ∨ wanted = some n then some t else none

inductive Tested (name : String) (as : Args) (h : World) : Statement → World → Prop where
  | compare : Read as h term (.primitive expected) t → Tested name as h (.compare term expected) t
  | increase : localVar h name = some (number n) → n < ArraySearch.limit →
      increment h name = some t → localVar t name = some (number (n+1)) → t.nodes = h.nodes →
      (wanted = none ∨ wanted = some n) → Tested name as h (.increase wanted) t

theorem tested (ok : test name as h stmt = some t) : Tested name as h stmt t := by
  cases stmt with
  | compare =>
    rw [test] at ok
    obtain ⟨⟨v,u⟩,seen,last⟩ := Assign.bind_some_iff.mp ok
    dsimp only at last
    split at last
    next same => cases last;subst v;exact .compare (read_iff.mp seen)
    next => cases last
  | increase =>
    rw [test] at ok
    obtain ⟨n,old,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,step,last⟩ := Assign.bind_some_iff.mp rest
    split at last
    next valid =>
      cases last
      obtain ⟨m,bound,pre,post,nodes⟩ := incremented step
      have eq : counter h name = some m := by
        rw [counter,pre]
        have value : ArraySearch.truncate (.ofNat m) = .natural m := by
          exact ArraySearch.trunc_nat (Nat.le_trans (Nat.le_of_lt bound) (by decide))
        dsimp only [Bind.bind,Option.bind]
        rw [value]
        dsimp only
        rw [ite_eq_left ⟨rfl,Nat.le_of_lt bound⟩]
      cases Option.some.inj (old.symm.trans eq)
      exact .increase pre bound step post nodes valid
    next => cases last

abbrev Statements := List Statement

def run (name : String) (as : Args) : Statements → World → Option World
  | [],h => some h
  | stmt :: rest,h => (test name as h stmt).bind (run name as rest)

inductive Ran (name : String) (as : Args) : Statements → World → World → Prop where
  | nil : Ran name as [] h h
  | cons : Tested name as h stmt t → Ran name as rest t u → Ran name as (stmt :: rest) h u

theorem ran (ok : run name as statements h = some t) : Ran name as statements h t := by
  induction statements generalizing h with
  | nil => cases ok;exact .nil
  | cons stmt rest ih =>
    rw [run] at ok
    obtain ⟨u,head,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons (tested head) (ih tail)

end JsProof.Test262.RegExpArrow
