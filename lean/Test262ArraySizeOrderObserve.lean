import Test262ArraySizeOrderInvoke

/-!
The hint-list check compares length and each SameValue operand on
the final heap. The counter check compares the actual IEEE Number.
Both observe the state retained by the refusal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySizeOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)
open Assign (indexKey)
open Iteration
open ArrayLocked.Read (literal fresh)

def entries (h : Memory) : Nat → List Text → Bool
  | _,[] => true
  | j,x::xs =>
    decide (Indexed.read h h.extra.log (indexKey j) = some (.primitive (.text x))) &&
    entries h (j+1) xs

def Observation.check (h : Memory) : Observation → Bool
  | .hints xs =>
    decide (Indexed.read h h.extra.log lengthKey =
      some (.primitive (.number (.ofNat xs.length)))) && entries h 0 xs
  | .calls _ expected => h.extra.count.sameValue expected

def Observation.Valid (h : Memory) : Observation → Prop
  | .calls _ expected => h.extra.count = expected
  | .hints xs => ∀ call,
      Get call h h.extra.log lengthKey (.object h.extra.log) h.nodes.length
        (.normal (.primitive (.number (.ofNat xs.length))),h) ∧
      ∀ j x tail, xs.drop j = x :: tail →
        Get call h h.extra.log (indexKey j) (.object h.extra.log) h.nodes.length
          (.normal (.primitive (.text x)),h)

variable {h z : Memory} {k j : Nat} {xs : List Text} {obs : Observation}

theorem each_hint (ok : entries h k xs = true) {x tail} (atIndex : xs.drop j = x::tail)
    (call : Calls State) :
    Get call h h.extra.log (indexKey (k+j)) (.object h.extra.log) h.nodes.length
      (.normal (.primitive (.text x)),h) := by
  induction xs generalizing k j with
  | nil => cases j <;> cases atIndex
  | cons y ys ih =>
    obtain ⟨read,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero =>
      cases atIndex
      exact Indexed.get_data (of_decide_eq_true read) call
    | succ j =>
      have step := ih rest (j:=j) atIndex
      rw [Nat.succ_add] at step
      exact step

theorem observed (ok : obs.check h = true) : obs.Valid h := by
  cases obs with
  | calls n expected => exact (Number.sameValue_iff _ _).mp ok
  | hints xs =>
    obtain ⟨size,values⟩ := Bool.and_eq_true_iff.mp ok
    refine fun call => ⟨Indexed.get_data (of_decide_eq_true size) call,?_⟩
    intro j x tail hit
    have seen := each_hint values hit call
    rw [Nat.zero_add] at seen
    exact seen

def one (m : Method) (e : Example) (h : Memory) : Option Memory := do
  let start ← reset e h
  let z ← attempt m start
  guard (e.check.check z)
  return z

structure PassedOne (m : Method) (e : Example) (h z : Memory) : Prop where
  start : ∃ t, reset e h = some t ∧ attempt m t = some z ∧ Refusal m t z
  status : e.check.check z = true
  observed : e.check.Valid z

theorem one_iff {m : Method} {e : Example} :
    one m e h = some z ↔ PassedOne m e h z := by
  constructor
  · intro ok
    obtain ⟨t,first,ok⟩ := unpack ok
    obtain ⟨u,ran,ok⟩ := unpack ok
    obtain ⟨_,value,done⟩ := unpack ok
    cases done
    exact ⟨⟨t,first,ran,refused ran⟩,guarded value,observed (guarded value)⟩
  · rintro ⟨⟨t,first,ran,_⟩,value,_⟩
    refine repack first (repack ran (repack (x:=()) ?_ rfl))
    rw [value];rfl
end JsProof.Test262.ArraySizeOrder
