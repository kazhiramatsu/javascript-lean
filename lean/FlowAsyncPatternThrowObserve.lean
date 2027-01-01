import FlowAsyncPatternThrowCall
import FlowSeries

/-! Inspect the optional exhausted generator in the outer environment,
    then run each subsequent global comparison on the shared binding
    machine. Reads use the live store rather than the expected event list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPatternThrowComposition
open AsyncPatternThrow
open BindingComposition (Reply Task machine expansion Code atomic atomStep chain next value Exact
  sequence_exact setup_exact binding_exact test_exact)
open Destructuring (entryState test global)
open Flow (Runs)

variable {p : AsyncPatternThrow.Program} {s t u : Store} {v : Val}

variable {item : Check} {checks : List Check} {name : Option String}

def runTest (test : Destructuring.Test) : Plan Unit :=
  (Flow.Plan.send (.check false test)).bind fun
  | .ok () => .done ()
  | .error _ => .blocked "postcondition threw"

theorem runTest_iff {q : Destructuring.Test} :
    Runs machine (runTest q) s () t ↔ (test false q).run s = some (.ok (),t) := by
  rw [runTest,Runs.bind_iff]
  constructor
  · rintro ⟨result,_,ran,done⟩
    cases result with
    | ok => cases done; exact (test_exact false _).mp ran
    | error => cases done
  · exact fun ok => ⟨_,_,(test_exact false q).mpr ok,.done⟩

def again : Option String → Plan Unit
  | none => .done ()
  | some x =>
    .read fun state =>
      if completed state x then runTest (.advance x)
      else .blocked "generator still has a pending value"

theorem again_iff (clear : s.locals = []) :
    Runs machine (again name) s () t ↔
      (∀ x, name = some x → Completed s x) ∧ t = s := by
  rw [← AsyncPatternThrow.probe_iff]
  cases name with
  | none =>
    rw [again,Runs.done_iff]
    exact ⟨fun h => ⟨rfl,h.2.symm⟩,fun h => ⟨rfl,h.2.symm⟩⟩
  | some x =>
    rw [again,Runs.read_iff,checkProbe]
    split
    next yes =>
      have seen := ((completed_iff _ _).mp yes).probe clear
      rw [runTest_iff,seen]
      exact ⟨fun h => by cases h; exact ⟨yes,rfl⟩,fun h => by cases h.2; rfl⟩
    next no => exact ⟨fun h => (by cases h),fun h => False.elim (no h.1)⟩

def compare (item : Check) : Plan Unit :=
  .read fun state =>
    if global state item.1 = some (.num item.2) then runTest (counter item)
    else .blocked "unexpected counter value"

theorem compare_iff (clear : s.locals = []) :
    Runs machine (compare item) s () t ↔ global s item.1 = some (.num item.2) ∧ t = mark s := by
  rw [compare,Runs.read_iff]
  split
  next yes =>
    rw [runTest_iff,one_counter clear yes]
    exact ⟨fun h => by cases h; exact ⟨yes,rfl⟩,fun h => by cases h.2; rfl⟩
  next no => exact ⟨fun h => (by cases h),fun h => False.elim (no h.1)⟩

def counters := Flow.Series.compile compare

theorem counters_iff (clear : s.locals = []) :
    Runs machine (counters checks) s () t ↔
      (∀ x ∈ checks, global s x.1 = some (.num x.2)) ∧ t = recorded checks.length s := by
  induction checks generalizing s with
  | nil =>
    rw [counters,Flow.Series.empty]
    exact ⟨fun eq => ⟨fun _ h => (nomatch h),eq.symm⟩,fun ok => ok.2.symm⟩
  | cons item checks ih =>
    rw [counters,Flow.Series.cons,List.forall_mem_cons,List.length_cons,recorded]
    constructor
    · rintro ⟨_,run,rest⟩
      obtain ⟨hit,rfl⟩ := (compare_iff clear).mp run
      obtain ⟨seen,last⟩ := (ih (s:=mark s) clear).mp rest
      exact ⟨⟨hit,seen⟩,last⟩
    · rintro ⟨⟨hit,seen⟩,last⟩
      exact ⟨_,(compare_iff clear).mpr ⟨hit,rfl⟩,(ih (s:=mark s) clear).mpr ⟨seen,last⟩⟩

theorem counters_append {xs ys : List Check} :
    Runs machine (counters (xs ++ ys)) s () t ↔
      ∃ u, Runs machine (counters xs) s () u ∧ Runs machine (counters ys) u () t :=
  Flow.Series.append

end JsProof.Test262.AsyncPatternThrowComposition
