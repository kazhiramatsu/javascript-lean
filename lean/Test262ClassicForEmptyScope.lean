import Test262ClassicForEmptyCounter
import Test262ClassicForDeepBindings

/-!
Direct eval and Script declaration scopes. The model assumes a fresh ordinary global and the unmodified direct eval intrinsic. A lexical slot exists only within a strict eval that declares this name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForEmpty
open ClassicForDeep (Cell)
open ForOf (Scalar)

inductive Context where
  | direct | nested
  deriving Lean.ToExpr, DecidableEq

/-- EvalDeclarationInstantiation creates a deletable global on a fresh name in
non-strict eval. An existing Script var keeps its descriptor. -/
inductive Site where
  | outer (configurable : Bool)
  | inner (shadowed : Cell)
  deriving DecidableEq

structure Store where
  global : Cell
  lexical : Option Scalar
  deriving DecidableEq

def evalVar (strict : Bool) (original : Cell) : Site :=
  if strict then .inner original else
    match original with
    | .missing => .outer true
    | .own flag _ => .outer flag

def Site.holding (site : Site) (value : Scalar) : Store :=
  match site with
  | .outer flag => ⟨.own flag value,none⟩
  | .inner original => ⟨original,some value⟩

def Store.read (s : Store) : Option Scalar :=
  match s.lexical with
  | some v => some v
  | none => match s.global with
    | .own _ v => some v
    | .missing => none

def Store.put (s : Store) (strict : Bool) (value : Scalar) : Option Store :=
  match s.lexical with
  | some _ => some {s with lexical := some value}
  | none => do pure ⟨← s.global.put strict value,none⟩

theorem resolve (site : Site) (strict : Bool) (old next : Scalar) :
    (site.holding old).read = some old ∧
    (site.holding old).put strict next = some (site.holding next) := by
  cases site <;> exact ⟨rfl,rfl⟩

theorem eval_existing (strict flag : Bool) (old value : Scalar) :
    ((evalVar strict (.own flag old)).holding value).global =
      .own flag (if strict then old else value) := by
  cases strict <;> rfl

structure Program where
  declares : Bool
  limit : Nat
  expected : Scalar := .undef
  deriving Lean.ToExpr

def location (kind : Context) (strict : Bool) (p : Program) : Site :=
  match kind with
  | .direct => .outer false
  | .nested => if p.declares then evalVar strict .missing else .outer false

/-- Every accepted write updates only the resolved binding of count. -/
def caller (kind : Context) (strict declares : Bool) (v : Scalar) : Cell :=
  match kind with
  | .nested =>
    if declares then (if strict then .missing else .own true v)
    else .own false v
  | .direct => .own false v

theorem visible (kind : Context) (strict : Bool) (p : Program) (x : Scalar) :
    ((location kind strict p).holding x).global = caller kind strict p.declares x := by
  cases kind <;> cases strict <;> cases p with
  | mk decl n _ => cases decl <;> rfl

def projection (kind : Context) (strict : Bool) (p : Program) (k : Nat) :=
  (location kind strict p).holding (.num k)

def CounterView (kind : Context) (strict : Bool) (p : Program) : Prop :=
  let site := location kind strict p
  (site.holding .undef).put strict (.num 0) = some (projection kind strict p 0) ∧
  (∀ k, k < p.limit →
    (projection kind strict p k).read = some (.num k) ∧
    (projection kind strict p k).put strict (.num (k+1)) =
      some (projection kind strict p (k+1)) ∧
    ClassicForUpdate.Exact k ∧ ClassicForUpdate.Exact (k+1)) ∧
  (projection kind strict p p.limit).read = some (.num p.limit) ∧
  (projection kind strict p p.limit).global = caller kind strict p.declares (.num p.limit)

theorem counters {p : Program} (small : p.limit ≤ 1000) (kind strict) :
    CounterView kind strict p := by
  let site := location kind strict p
  refine ⟨(resolve site strict _ _).2,?_,(resolve site strict _ .undef).1,
    visible kind strict p _⟩
  intro k more
  have h := resolve site strict (.num k) (.num (k+1))
  exact ⟨h.1,h.2,increment_exact small more⟩

end JsProof.Test262.ClassicForEmpty
