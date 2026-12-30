import Test262IdentifierWalkScope
import Test262IdentifierWalkMask
import ObjectArraySearchProbe

/-!
Strict equality compares the returned primitive with the expected literal. The separate symbol case compares SameValue. The global-name lookup outside with is also established in each local environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierWalk
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (V initial)
open Compound.Env (Record)

inductive Expected where
  | integer (n : Nat)
  | undef
  | str (s : Text)
  deriving Repr, Lean.ToExpr

def Expected.value : Expected → V
  | .integer n => number n
  | .undef => .undef
  | .str s => txt s

inductive Program where
  | call (g : Nat) (box : Option Text) (body : Body) (expected : Expected)
  | mark (g expected : Nat)
  deriving Repr, Lean.ToExpr

def equal := ArraySearch.equal .indexOf

def approved (mode : Option Bool) : Program → Bool
  | .call g none p expect => mode.isNone && equal (p.expected (number g)) expect.value
  | .call _ (some t) _ expect => decide (mode = some false) && equal (txt t) expect.value
  | .mark g e => mode.isNone && decide (number g = number e)

def required (mode : Option Bool) (strict : Bool) := mode = none ∨ mode = some strict

def Returned (strict : Bool) (g : V) (box : Option V) (p : Body)
    (actual : V) :=
  let start := heap g box
  let s := atReturn (enter strict p start) p
  let chain := activate p.nested parent
  Setup strict g box ∧ Entered strict p start ∧
  Resolved strict s "x" chain p.owner (p.expected g) ∧
  match box with
  | none => Resolved strict s "x" chain p.owner actual
  | some v =>
    strict = false ∧ Resolved strict s "myObj" chain root (.object 5) ∧
    Get GlobalTop.absent s.heap 5 mask (.object 5) s.heap.nodes.length (.normal .undef,s.heap) ∧
    Resolved strict s "x" (child::chain) child actual ∧ actual = v

theorem returned (strict : Bool) (g : V) (p : Body) :
    Returned strict g none p (p.expected g) :=
  ⟨setup ..,entered ..,unmasked ..,unmasked ..⟩

theorem intercepted (g v : V) (p : Body) : Returned false g (some v) p v := by
  obtain ⟨look,visible,inner,outerRead⟩ := nearer g v p
  exact ⟨setup ..,entered ..,outerRead,rfl,look,visible,inner,rfl⟩

def Observed (mode : Option Bool) (strict : Bool) (p : Program) : Prop :=
  approved mode p = true ∧ required mode strict ∧
  match p with
  | .call g box b expected =>
    ∃ value, Returned strict (number g) (box.map txt) b value ∧ equal value expected.value = true
  | .mark g e => Unscopables strict (number g) ∧ number g = number e

theorem evaluated (selected : required mode strict) (ok : approved mode p = true) :
    Observed mode strict p := by
  refine ⟨ok,selected,?_⟩
  cases p with
  | mark g e => exact ⟨hidden_only_in_with ..,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2⟩
  | call g box b expected =>
    cases box with
    | none => exact ⟨_,returned ..,(Bool.and_eq_true_iff.mp ok).2⟩
    | some v =>
      have m : mode = some false := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      rw [m] at selected
      have eq : strict = false := Option.some.inj (selected.resolve_left (by intro h;cases h)).symm
      subst strict
      exact ⟨_,intercepted ..,(Bool.and_eq_true_iff.mp ok).2⟩

end JsProof.Test262.IdentifierWalk
