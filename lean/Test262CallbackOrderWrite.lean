import Test262CallbackOrderRealm

/-!
The source and expectation lists are extra checked witnesses of the scan and sorted values. Once validated, the original sort invocation returns the receiver after exactly these writes. Any refused scan, unsupported comparison or failed write rejects the case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallbackOrder
open Objects
open GeneratorMeta (V num key fn ascii unpack repack)
open FunctionReturn (Frame enter)
open Values (Number Text)
open SortScripts (Realm State)
open Objects.ArraySort (Keyer SortKey le)

def mutate (s : Setup) (xs ys : List Nat) : Option Realm := do
  let (.normal p,h) ← ArraySort.prepare s.ops s.heap s.request | none
  let (.normal values,t) ← ArraySort.scan s.ops p h 0 [] xs.length | none
  guard (values = elements xs)
  let ordered ← ArraySort.sorted descending values
  guard (ordered = elements ys)
  let (.normal (),u) ← ArrayRange.perform s.ops.range t (ArraySort.script p ordered) | none
  pure u

def Wrote (s : Setup) (xs ys : List Nat) (u : Realm) : Prop :=
  ∃ p h t work,
    ArraySort.prepare s.ops s.heap s.request = some (.normal p,h) ∧
    ArraySort.Visits s.ops p h 0 [] (.normal (elements xs),t) work ∧ work ≤ xs.length ∧
    ArraySort.Ordered descending (elements xs) (elements ys) ∧
    ArrayRange.Steps s.ops.range t (ArraySort.script p (elements ys)) (.normal (),u)

variable {s : Setup} {xs ys : List Nat} {u : Realm}

theorem mutate_iff : mutate s xs ys = some u ↔ Wrote s xs ys u := by
  constructor
  · intro ok
    obtain ⟨⟨reply,h⟩,start,ok⟩ := unpack ok
    cases reply with
    | typeError | throwValue => cases ok
    | normal p =>
    obtain ⟨⟨response,t⟩,seen,ok⟩ := unpack ok
    cases response with
    | typeError | throwValue => cases ok
    | normal values =>
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases (ScopeEval.allowed eq).symm
    obtain ⟨result,sorted,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    cases (ScopeEval.allowed eq).symm
    obtain ⟨⟨last,final⟩,writes,ok⟩ := unpack ok
    cases last with
    | typeError | throwValue => cases ok
    | normal token =>
    cases token
    cases ok
    obtain ⟨work,visited,room⟩ := ArraySort.scan_iff.mp seen
    exact ⟨p,h,t,work,start,visited,room,ArraySort.sorted_iff.mp sorted,
      ArrayRange.perform_iff.mp writes⟩
  · rintro ⟨p,h,t,work,start,visited,room,sorted,writes⟩
    refine repack start (repack (visited.run room) ?_)
    have test (v : List V) : (guard (v = v) : Option Unit) = some () :=
      ite_eq_left rfl
    exact repack (test _) (repack (ArraySort.sorted_iff.mpr sorted)
      (repack (test _) (repack writes.result rfl)))

theorem Wrote.invoke (ok : Wrote s xs ys u) :
    ArraySort.invoke s.ops s.heap s.request xs.length = some (.normal (.object s.array),u) := by
  obtain ⟨p,h,t,work,start,visited,room,sorted,writes⟩ := ok
  obtain ⟨comparator,_,ret,_⟩ := prepared start
  rw [← comparator] at sorted
  refine ArraySort.invoke_iff.mpr ⟨work,?_,room⟩
  rw [← ret]
  exact ArraySort.Executes.ordered start visited sorted writes

theorem Wrote.result (ok : Wrote s xs ys u) (strict : Bool) :
    Guaranteed strict (elements xs) (elements ys) := by
  obtain ⟨_,_,_,_,_,_,_,order,_⟩ := ok
  exact (guarantee_iff strict).mp (ArraySort.sorted_iff.mpr order)

end JsProof.Test262.CallbackOrder
