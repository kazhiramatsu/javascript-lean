import Test262AsyncIteratorThisBox

/-!
The admitted receiver forms are primitives, the ordinary global
object, the named empty object and fresh primitive wrappers. None
of these is callable. Unsupported projections cannot satisfy even
a negative assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThis
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorConstruct (Active World Trace Event store ready pull write unit delivered)
open ArrayCallback (bindThis BindsThis)

def Projection.read (h : Memory) (self : V) : Projection → Option V
  | .self => some self
  | .tag => some (IntrinsicType.typeOf (fun _ => false) self)
  | .primitive => unbox h self

def Claim.run (h : Memory) (self : V) (c : Claim) : Bool :=
  match c.expression.read h self with
  | some x => decide (decide (x = c.expected.value) = c.same)
  | none => false

def Correct (h : Memory) (self : V) (c : Claim) : Prop :=
  ∃ v, c.expression.read h self = some v ∧ (v = c.expected.value ↔ c.same = true)

theorem claim_iff {h : Memory} {v : V} {c : Claim} :
    c.run h v = true ↔ Correct h v c := by
  unfold Claim.run Correct
  cases got : c.expression.read h v with
  | none =>
    constructor
    · intro bad;cases bad
    · rintro ⟨_,bad,_⟩;cases bad
  | some y =>
    constructor
    · intro ok
      have eq := of_decide_eq_true ok
      refine ⟨y,rfl,?_⟩
      rw [← eq]
      exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩
    · rintro ⟨w,eq,correct⟩
      cases eq
      apply decide_eq_true
      cases e : c.same with
      | true => exact decide_eq_true (correct.mpr e)
      | false =>
        apply decide_eq_false
        intro yes
        have no := correct.mp yes
        rw [e] at no
        cases no

def invocation (strict : Bool) (c : Loop) (h : Memory) (args : List V) :
    Option Memory := do
  let (self,t) ← bind strict h c.receiver
  let [_,_] := args | none
  guard (c.claims.all (Claim.run t self))
  return t

theorem confirmed {strict c h t args}
    (ok : invocation strict c h args = some t) :
    ∃ self x k, args = [x,k] ∧ BindsThis box IteratorCells.Id.global h strict c.receiver self t ∧
       ∀ p, p ∈ c.claims → Correct t self p := by
  obtain ⟨⟨self,u⟩,hit,ok⟩ := unpack ok
  dsimp only at ok
  split at ok
  · next x k =>
    obtain ⟨_,claims,ok⟩ := unpack ok
    cases ok
    have checked := guarded claims
    rw [Values.checked_all] at checked
    exact ⟨_,_,_,rfl,ArrayCallback.bindThis_iff.mp hit,fun p h => claim_iff.mp (checked p h)⟩
  · cases ok

theorem mode_exact {c h t x k} (hit : invocation true c h [x,k] = some t) :
    t = h ∧ ∀ p, p ∈ c.claims → Correct h c.receiver p := by
  obtain ⟨_,_,_,_,bound,checks⟩ := confirmed hit
  cases bound
  exact ⟨rfl,checks⟩
end JsProof.Test262.AsyncIteratorThis
