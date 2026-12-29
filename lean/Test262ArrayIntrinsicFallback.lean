import Test262ArrayIntrinsicProxy

/-!
Dispatch is through the immutable function identity even though its
public binding is absent. A successful certificate must exhibit a normal
join lookup and a non-callable result before the intrinsic runs. Abrupt
cases cannot be discharged by mistaking a getter failure for IsArray.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIntrinsic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ObjectTag (World Native)
open Tagging (tagKey)
open ObjectBox (Brand)

open ObjectTag (allocate record link shape ordinary callback call)
open Iteration

def isCallable (h : World) : V → Bool
  | .object i => ObjectTag.callable h i
  | _ => false

def intrinsic : V := .object ObjectTag.stringMethod

def dispatch : ArrayJoin.Dispatch ObjectTag.State where
  base := { box := fun _ _ => none, get := read, has := fun _ _ _ => none,
            convert := fun _ _ => none }
  callable := isCallable
  intrinsic := intrinsic
  call h f r args :=
    if f = intrinsic ∧ args = [] then Tagging.run tagger h r else none

theorem after_get {h t : World} {i : Nat} {f : V}
    (got : read h i joinKey = some (.normal f,t))
    (skip : isCallable t f = false) :
    ArrayJoin.stringify dispatch h (.object i) = Tagging.run tagger t (.object i) := by
  have box : ArraySearch.toObject dispatch.base h (.object i) = some (.normal i,h) := rfl
  rw [ArrayJoin.fallback box got skip]
  change (if intrinsic = intrinsic ∧ ([] : List V) = [] then Tagging.run tagger t (.object i) else none) = _
  exact ite_eq_left ⟨rfl,rfl⟩

def fallback (h : World) (i : Nat) : ObjectTag.ResultOf := do
  let (.normal f,t) ← read h i joinKey | none
  guard (!isCallable t f)
  Tagging.run tagger t (.object i)

structure Dispatched (h : World) (i : Nat) (out : ObjectTag.Response) : Prop where
  executes : ArrayJoin.Stringifies dispatch h (.object i) out
  target : ∃ f t, read h i joinKey = some (.normal f,t) ∧ isCallable t f = false ∧
    Tagging.Describes tagger t (.object i) out

theorem dispatched {h i out} (ok : fallback h i = some out) : Dispatched h i out := by
  obtain ⟨⟨status,t⟩,got,ok⟩ := unpack ok
  cases status with
  | normal f =>
    obtain ⟨_,skip,done⟩ := unpack ok
    have no := guarded skip
    rw [Bool.not_eq_true'] at no
    exact ⟨ArrayJoin.stringify_iff.mp ((after_get got no).trans done),
      f,t,got,no,Tagging.sound done⟩
  | _ => cases ok

/-- Post-lookup classification fails before a second property access. -/
theorem revoked_during_get {h t : World} {i : Nat}
    (got : read h i joinKey = some (.normal .undef,t))
    (revoked : Arrays.classify tagger.brands t (.object i) t.nodes.length = some .typeError) :
    Arrays.Classifies tagger.brands t (.object i) .typeError ∧
      ArrayJoin.stringify dispatch h (.object i) = some (.typeError,t) := by
  refine ⟨Arrays.classify_sound revoked,?_⟩
  rw [after_get got rfl,
    Tagging.coerced (i:=i) (t:=t) (by rfl),Tagging.finish,revoked]

def checkRevoked (t : World) (i : Nat) :=
  decide (link t i = .revoked) &&
    decide (Arrays.classify tagger.brands t (.object i) t.nodes.length = some .typeError)

def exact (h : World) (i : Nat) (e : Expect) : Bool :=
  match e with
  | .throws false =>
    match read h i joinKey with
    | some (.normal (.primitive .undef),t) => checkRevoked t i
    | _ => false
  | _ => true

def Exact (h : World) (i : Nat) (e : Expect) : Prop :=
  e = .throws false → ∃ t, read h i joinKey = some (.normal .undef,t) ∧
    link t i = .revoked ∧ Arrays.Classifies tagger.brands t (.object i) .typeError ∧
    ArrayJoin.stringify dispatch h (.object i) = some (.typeError,t)

theorem exact_reason {h i e} (ok : exact h i e = true) : Exact h i e := by
  rintro rfl
  rw [exact] at ok
  split at ok
  next t found =>
    obtain ⟨revoked,bad⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨t,found,of_decide_eq_true revoked,revoked_during_get found (of_decide_eq_true bad)⟩
  next => cases ok
end JsProof.Test262.ArrayIntrinsic
