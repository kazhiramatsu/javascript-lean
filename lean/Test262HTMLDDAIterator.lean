import Test262HTMLDDAGetMethod
import ObjectIteratorFlattenable
import ObjectArrayCreate
import Test262SymbolIdentity

/-! Shared GetMethod and GetIteratorFromMethod subpath for the
branded callable. Null and undefined are results, not missing
methods. The TypeError below comes from requiring an object after
the call successfully returned null. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.HTMLDDAIterator
open Objects
open Assignment.Closing (Hooks)
open HTMLDDAGetMethod
open GeneratorMeta (V guarded)

def iteratorKey := Key.symbol Symbols.Constant.iterator.id
def asyncKey := Key.symbol Symbols.Constant.asyncIterator.id

def call : Calls Trace := fun i self args h =>
  (HTMLDDAGetMethod.invoke h (.object i) self args).getD (.typeError,logEvent h .unsupported)

def ops : Hooks Trace := ⟨call,fun _ i => decide (i = slot)⟩

theorem applied (h : World) (self : V) (args : List V) (ok : Supported args) :
    call slot self args h = (.normal (.primitive .null),logEvent h (.call self args)) := by
  cases args with
  | nil => rfl
  | cons v more =>
    cases v with
    | primitive p =>
      cases p with
      | undef => rfl
      | text s => cases s with
        | nil => rfl
        | cons => cases ok
      | _ => cases ok
    | _ => cases ok

def method (h : World) (i : ObjectId) (k : Key) : Option World := do
  let (.normal fn,t) ← Objects.get call h i k (.object i) h.nodes.length | none
  guard (decide (fn = tag))
  return t

def Method (h : World) (i : ObjectId) (k : Key) (u : World) :=
  Get call h i k (.object i) h.nodes.length (.normal tag,u) ∧
  HTMLDDA.nullish tag = false ∧ ops.callable u slot = true

theorem method_ok {h i k u} (ok : method h i k = some u) : Method h i k u := by
  unfold method at ok
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    obtain ⟨_,same,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    rw [of_decide_eq_true (guarded same)] at hit
    exact ⟨get_iff.mpr hit,rfl,rfl⟩
  · cases rest

def after (h : World) (i : ObjectId) := logEvent h (.call (.object i) [])

def Rejected (h : World) (i : ObjectId) (t : World) :=
  Keyed.Constructor.call ops h i [] tag = (.normal (.primitive .null),t) ∧
  Iteration.requireObject (Keyed.Constructor.call ops h i [] tag) = (.typeError,t) ∧
  t.nodes = h.nodes ∧ t.extra = h.extra ++ [.call (.object i) []]

theorem rejected (h : World) (i : ObjectId) : Rejected h i (after h i) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem acquire {h i k u} (ok : method h i k = some u) :
    Method h i k u ∧ Rejected u i (after u i) := ⟨method_ok ok,rejected _ _⟩

end JsProof.Test262.HTMLDDAIterator
