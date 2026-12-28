import Test262ClassicForDeepLaw

/-!
Project the fresh ordinary global environment onto the names of
the program. Var creates non-configurable writable data properties.
A first unresolvable assignment creates an ordinary configurable
property in sloppy code. A self-assignment must read its value first.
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

inductive Mode where
  | both | sloppy
  deriving Lean.ToExpr, DecidableEq

inductive Name where
  | deep | out | index (n : Nat)

structure Layout where
  mode : Mode
  mixed : Bool
  deriving Lean.ToExpr

def headSites : List Nat := [0,1,4,5,7,8]

def inlineVar (l : Layout) (i : Nat) := l.mixed && headSites.contains i

def Layout.permitted (l : Layout) (strict : Bool) : Bool :=
  !strict || decide (l.mode = .both)

/-- Only names in the nine-level grammar have admitted sites. -/
def Name.admitted : Name → Prop
  | .index i => i < 9
  | _ => True

def hoisted (l : Layout) : Name → Bool
  | .deep => true
  | .out => decide (l.mode = .both)
  | .index i => decide (i < 9) && (inlineVar l i || decide (l.mode = .both))

def probed (l : Layout) : Name → Bool
  | .deep => true
  | .out => false
  | .index i => decide (i < 9) && inlineVar l i

inductive Cell where
  | missing
  | own (configurable : Bool) (value : Scalar)
  deriving DecidableEq

def initial (l : Layout) (name : Name) : Cell :=
  if hoisted l name then .own false .undef else .missing

def Cell.put (strict : Bool) (v : Scalar) : Cell → Option Cell
  | .own flag _ => some (.own flag v)
  | .missing => if strict then none else some (.own true v)

def Cell.self (strict : Bool) : Cell → Option Cell
  | .missing => none
  | .own flag v => (Cell.own flag v).put strict v

theorem self_access (l : Layout) (strict : Bool) (name : Name) (early : probed l name = true) :
    (initial l name).self strict = some (.own false .undef) := by
  have has : hoisted l name = true := by
    cases name with
    | deep => rfl
    | out => cases early
    | index n =>
      rw [probed,Bool.and_eq_true] at early
      rw [hoisted,early.1,early.2]
      rfl
  rw [initial,has]
  rfl

theorem binding (l : Layout) {strict : Bool} (allowed : l.permitted strict = true)
    {name : Name} (used : name.admitted) (v : Scalar) :
    (initial l name).put strict v = some (.own (!hoisted l name) v) := by
  cases h : hoisted l name with
  | true => rw [initial,h];rfl
  | false =>
    rw [initial,h]
    cases strict with
    | false => rfl
    | true =>
      have paired : l.mode = .both := of_decide_eq_true allowed
      cases name with
      | deep => cases h
      | out => rw [hoisted,paired] at h;cases h
      | index i =>
        have small : i < 9 := used
        rw [hoisted,paired,decide_eq_true small] at h
        cases cell : inlineVar l i <;> rw [cell] at h <;> cases h

theorem strict_rejects_implicit (mixed : Bool) :
    (initial ⟨.sloppy,mixed⟩ .out).put true (.text []) = none := rfl

theorem later_write (strict flag old v) :
    (Cell.own flag old).put strict v = some (.own flag v) := rfl

structure BoundNames (l : Layout) (strict : Bool) : Prop where
  allowed : l.permitted strict = true
  probes : ∀ n, probed l n = true → (initial l n).self strict = some (.own false .undef)
  first : ∀ n, n.admitted → ∀ v, (initial l n).put strict v = some (.own (!hoisted l n) v)
  next : ∀ flag old v, (Cell.own flag old).put strict v = some (.own flag v)

theorem bindings {l strict} (allowed : Layout.permitted l strict = true) : BoundNames l strict :=
  ⟨allowed,self_access l strict,fun _ used => binding l allowed used,later_write strict⟩

end JsProof.Test262.ClassicForDeep
