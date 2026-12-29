import Test262EntryArrayObserve
import ObjectStringRequire

/-! An accepting run exhibits an unbounded AddEntriesFromIterable
derivation and the corresponding fresh target or TypeError.
Assertions depend on the returned object and the final heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryArray
open Objects
open Keyed.Constructor (End)
open Assignments (ascii)

def actualType : Option Values.Text := do
  let h ← seed .plain
  let .object f ← Iteration.Indexed.read h objectId apiKey | none
  return ascii (if callable h f then "function" else "object")

theorem function_type : actualType = some (ascii "function") := rfl

def execute (init : Init) (xs : List Entry) : Option (ObjectId × End State) := do
  let (src,h) ← source init xs
  let out ← FromEntries.run (policy init) (24 + 8 * xs.length) h src
  guard (!out.heap.extra.invalid)
  return (h.nodes.length,out)

def Execution (init : Init) (xs : List Entry) (i : ObjectId) (out : End State) :=
  ∃ src h, source init xs = some (src,h) ∧ i = h.nodes.length ∧ h.node i = none ∧
    FromEntries.Applied (policy init) h src out ∧ out.heap.extra.invalid = false

theorem executed (ok : execute init xs = some (i,out)) : Execution init xs i out := by
  obtain ⟨⟨src,h⟩,built,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨z,ran,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨safe,done⟩ := DescriptorScripts.guard_then.mp more
  cases done
  exact ⟨src,h,built,rfl,h.allocate_fresh {},FromEntries.sound ran,(Bool.not_eq_true' _).mp safe⟩

def returning (init : Init) (xs : List Entry) : Option (ObjectId × Store) := do
  let (i,out) ← execute init xs
  guard (decide (out.phase = .complete))
  guard (decide (out.result = .normal (.object i)))
  return (i,out.heap)

def Returns (init : Init) (xs : List Entry) (i : ObjectId) (h : Store) :=
  Execution init xs i ⟨.complete,.normal (.object i),h⟩

theorem returned (ok : returning init xs = some (i,h)) : Returns init xs i h := by
  obtain ⟨⟨id,⟨stage,result,t⟩⟩,did,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨phase,more⟩ := DescriptorScripts.guard_then.mp more
  obtain ⟨normal,done⟩ := DescriptorScripts.guard_then.mp more
  have p : stage = .complete := of_decide_eq_true phase
  have n : result = .normal (.object id) := of_decide_eq_true normal
  cases p; cases n; cases done
  exact executed did

def checkTests (support : Support) (h : Store) (i : ObjectId) (tests : List Test) :=
  !tests.isEmpty && tests.all (observe support h i)

theorem checked_tests {tests : List Test} (init : Init)
    (ok : tests.all (observe support h i) = true) (member : x ∈ tests) :
    Observed init support h i x := by
  induction tests with
  | nil => cases member
  | cons a rest ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases member with
    | head => exact observed init first
    | tail _ m => exact ih tail m

def accepted (support : Support) : Code → Bool
  | .missing api => decide (actualType = some api) &&
      decide (Strings.Require.require (Strings.Require.receiver []) = .typeError)
  | .rejected api xs =>
    match execute .plain xs with
    | none => false
    | some (_,out) => decide (actualType = some api) &&
        decide (out.phase = .notPair) && decide (out.result = .typeError)
  | .inspect init xs tests =>
    match returning init xs with
    | none => false
    | some (i,h) => checkTests support h i tests
  | .verify xs name stmt =>
    match returning .plain xs with
    | none => false
    | some (i,h) => decide (support = .property) &&
        (DescriptorScripts.step false true (verifyStore h i name) stmt).isSome

def Verified (support : Support) : Code → Prop
  | .missing api => actualType = some api ∧
      Strings.Require.require (Strings.Require.receiver []) = .typeError
  | .rejected api xs => ∃ i out, Execution .plain xs i out ∧ actualType = some api ∧
      out.phase = .notPair ∧ out.result = .typeError
  | .inspect init xs tests => ∃ i h, Returns init xs i h ∧ tests.isEmpty = false ∧
      ∀ test ∈ tests, Observed init support h i test
  | .verify xs name stmt => support = .property ∧ ∃ i h t, Returns .plain xs i h ∧
      DescriptorScripts.Acts false true (verifyStore h i name) stmt t

theorem accepted_sound (ok : accepted support c = true) : Verified support c := by
  cases c with
  | missing api =>
    rw [accepted] at ok
    obtain ⟨typed,error⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨of_decide_eq_true typed,of_decide_eq_true error⟩
  | rejected api xs =>
    rw [accepted] at ok
    cases ran : execute .plain xs with
    | none => rw [ran] at ok; cases ok
    | some pair =>
      obtain ⟨i,out⟩ := pair
      rw [ran] at ok
      obtain ⟨more,error⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨typed,notPair⟩ := Bool.and_eq_true_iff.mp more
      exact ⟨i,out,executed ran,of_decide_eq_true typed,
        of_decide_eq_true notPair,of_decide_eq_true error⟩
  | inspect init xs tests =>
    rw [accepted] at ok
    cases ran : returning init xs with
    | none => rw [ran] at ok; cases ok
    | some pair =>
      obtain ⟨i,h⟩ := pair
      rw [ran] at ok
      obtain ⟨nonempty,all⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨i,h,returned ran,(Bool.not_eq_true' _).mp nonempty,
        fun _ hit => checked_tests init all hit⟩
  | verify xs name stmt =>
    rw [accepted] at ok
    cases ran : returning .plain xs with
    | none => rw [ran] at ok; cases ok
    | some pair =>
      obtain ⟨i,h⟩ := pair
      rw [ran] at ok
      obtain ⟨helper,executed⟩ := Bool.and_eq_true_iff.mp ok
      cases checked : DescriptorScripts.step false true (verifyStore h i name) stmt with
      | none => rw [checked] at executed; cases executed
      | some t =>
        exact ⟨of_decide_eq_true helper,i,h,t,returned ran,DescriptorScripts.step_iff.mp checked⟩

end JsProof.Test262.EntryArray
