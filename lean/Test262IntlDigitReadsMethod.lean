import Test262IntlDigitOptionsCalls
import Test262IntlDigitOptionsMoney
import Test262IntlLegacyRealm

/-!
A call with Intl as the receiver uses NumberFormat as the default
NewTarget. The namespace object does not satisfy OrdinaryHasInstance,
so the same freshly allocated object is returned even on hosts with
the optional chaining legacy behavior.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitReads
open Values Objects


open Intl
open Intl.Digits (Input Parts Limits)
open IntlDigitOptions (Constructed value before Returned Failed slots)
open IntlConstruction (ctor root proto)
open Intl.Options (field)
open IntlLegacy (ownOps)

def entries (x : Number) : Digits.Access.Entries := [("maximumSignificantDigits",value x)]
def args (x : Number) : Input := {last:=some x}
def home (x : Number) := before .missing (entries x)

def low := field "minimumSignificantDigits"
def high := field "maximumSignificantDigits"
def output (o : Object) (a b : Nat) :=
  (o.put low (.fresh (ArrayCallback.indexValue a))).put high (.fresh (ArrayCallback.indexValue b))
def stored (x : Number) (o : Object) (a b : Nat) :=
  ((home x).allocate (output o a b)).2

def chosen (x : Number) (o : Object) (a b : Nat) (legacy : SymbolId) (enabled : Bool) :=
  Legacy.method (ownOps legacy) enabled .number slots (.object 14) [] (home x) fun _ _ h =>
    let (i,t) := h.allocate (output o a b)
    some (.normal (.object i : Objects.Value),t)

structure Observed (x : Number) (a b : Nat) : Prop where
  fresh : Constructed .missing (entries x) .decimal (args x)
    (.ok ⟨none,some ⟨a,b⟩,1,.auto⟩)
  allocated : (home x).node 14 = some (ConstructorRealm.instanceObject proto)
  defaultTarget : (ConstructorRealm.instanceObject proto).prototype = some proto
  separate : ∀ id enabled, Legacy.chain (ownOps id) enabled none (.object root) 14 (home x) =
    some (.normal (.object 14),home x)
  branded : ∀ o id enabled, chosen x o a b id enabled =
    some (.normal (.object (home x).nodes.length),stored x o a b)
  first : ∀ o call, Get call (stored x o a b) (home x).nodes.length low
    (.object (home x).nodes.length) 1 (.normal (ArrayCallback.indexValue a),stored x o a b)
  last : ∀ o call, Get call (stored x o a b) (home x).nodes.length high
    (.object (home x).nodes.length) 1 (.normal (ArrayCallback.indexValue b),stored x o a b)

def valid (x : Number) (a b : Nat) :=
  match Digits.check (args x) .decimal with
  | .ok p => decide (p = (⟨none,some ⟨a,b⟩,1,.auto⟩ : Parts))
  | _ => false

theorem observed {x a b} (ok : valid x a b = true) : Observed x a b := by
  have actual : Digits.check (args x) .decimal = .ok ⟨none,some ⟨a,b⟩,1,.auto⟩ := by
    rw [valid] at ok
    split at ok
    next p eq => rw [eq,of_decide_eq_true ok]
    next => contradiction
  refine ⟨IntlDigitOptions.constructed _ rfl actual,rfl,rfl,?_,?_,?_,?_⟩
  · exact fun _ _ => Legacy.unlinked (HasInstance.run_iff.mp rfl)
  · intro o id enabled
    rw [chosen,Legacy.method,Legacy.branded (f:=.number) rfl]
    rfl
  · intro o call
    have val : (output o a b).own low = some (.fresh (ArrayCallback.indexValue a)) :=
      (Object.own_put_other _ (by decide : low ≠ high) _).trans (Object.own_put ..)
    exact ⟨_,.own (Heap.node_allocate _ _) val,.data⟩
  · exact fun _ _ => ⟨_,.own (Heap.node_allocate _ _) (Object.own_put ..),.data⟩

end JsProof.Test262.IntlDigitReads
