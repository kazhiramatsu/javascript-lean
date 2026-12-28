import Test262ApplyEffectsReject

/-!
Normal return observations. A sparse input is built with its true
array length and only the present elements. The resulting arguments
object is read through the ordinary property semantics. All comparisons
are SameValue on the closed primitive and identity domain.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ApplyEffects
open Objects Objects.FunctionDispatch Objects.FunctionDispatch.Effects
open Objects.Assign (lengthKey indexKey)
open Values (Number Text)

def reads (h : Store) (base : V) (k : Objects.Key) : Option V := do
  let .object i := base | none
  let (.normal value,t) ← ops.get h i k | none
  guard (decide (t = h))
  return value

theorem read_get {h : Store} {i : ObjectId} {k : Objects.Key} {v : V}
    (ok : reads h (.object i) k = some v) :
    Objects.Get getters h i k (.object i) h.nodes.length (.normal v,h) := by
  obtain ⟨⟨res,t⟩,hit,more⟩ := Assign.bind_some_iff.mp ok
  cases res with
  | normal x =>
    by_cases eq : t = h
    · subst t
      simp only [decide_true,guard,ite_true,Bind.bind,Option.bind,Pure.pure] at more
      cases more
      exact ordinary_get.mp hit
    · simp [guard,eq] at more
      cases more
  | _ => cases more

def observe (h : Store) : Position → Option V
  | .count => some (num h.extra.count)
  | pos => do
    let some root := h.extra.result | none
    if pos == .bound then return ← reads h (.object root) (own "thisArg")
    let args ← reads h (.object root) (own "args")
    match pos with
    | .size => reads h args lengthKey
    | .argument n => reads h args (indexKey n)
    | _ => none

def verified (h : Store) (a : Assertion) := decide (observe h a.atPos = some a.expected)

def makeArray (h : Store) (slots : List (Option V)) :=
  h.allocate (Arrays.build (some arrayProto) slots.length slots)

def accepted (strict : Bool) (slots : List (Option V)) (tests : List Assertion) : Bool :=
  let (id,h) := makeArray initial slots
  match runList .reflect strict .report h (.object receiver) (.object id) with
  | some (.normal .undef,t) => !tests.isEmpty && tests.all (verified t)
  | _ => false

def Reported (strict : Bool) (slots : List (Option V)) (tests : List Assertion) :=
  let (id,h) := makeArray initial slots
  ∃ t, Returned strict .report h (.object receiver) id 64 .undef t ∧
    tests ≠ [] ∧ ∀ a ∈ tests, observe t a.atPos = some a.expected

theorem all_checked {h : Store} {tests : List Assertion}
    (all : tests.all (verified h) = true) {a : Assertion} (mem : a ∈ tests) :
    observe h a.atPos = some a.expected := by
  induction tests with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp all
    cases mem with
    | head => exact of_decide_eq_true first
    | tail _ inside => exact ih rest inside

theorem reported {strict slots tests} (ok : accepted strict slots tests = true) :
    Reported strict slots tests := by
  unfold accepted at ok
  unfold Reported
  cases eq : makeArray initial slots with
  | mk id h =>
    rw [eq] at ok
    dsimp only at ok ⊢
    split at ok
    next t step =>
      obtain ⟨one,all⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨t,returned.mp step,?_,?_⟩
      · rintro rfl
        cases one
      · intro a mem
        exact all_checked all mem
    next => cases ok

def identical (strict : Bool) (self : V) (slots : List (Option V)) :=
  let (id,h) := makeArray initial slots
  match runList .reflect strict .identity h self (.object id) with
  | some (.normal v,_) => decide (v = Objects.Value.object receiver)
  | _ => false

def SameIdentity (strict : Bool) (self : V) (slots : List (Option V)) :=
  let (id,h) := makeArray initial slots
  ∃ t, Returned strict .identity h self id 64 (.object receiver) t

theorem same_identity {strict self slots} (ok : identical strict self slots = true) :
    SameIdentity strict self slots := by
  unfold identical at ok
  unfold SameIdentity
  cases eq : makeArray initial slots with
  | mk id h =>
    rw [eq] at ok
    dsimp only at ok ⊢
    split at ok
    next v t step =>
      have same := of_decide_eq_true ok
      subst v
      exact ⟨t,returned.mp step⟩
    next => cases ok

end JsProof.Test262.ApplyEffects
