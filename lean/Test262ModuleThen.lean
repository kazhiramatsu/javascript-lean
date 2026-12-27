import Test262ModuleThenTerminal

/-!
A successful import observation starts at the unmodified caller and
fixture list. Both Script variants share the same validated grammar.
A paired wrong expectation must actually throw in a reaction and reach
the test harness through the rejection branch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

open Objects

def check (ctx : Context) (files : List Modules.File) : Bool :=
  match Read.graph ctx files with
  | none => false
  | some r =>
    match evaluate r with
    | none => false
    | some s => valid r s

def probe (ctx : Context) (files : List Modules.File) : Option Bool := do
  let r ← Read.graph ctx files
  let s ← evaluate r
  if valid r s then return true
  guard (failed r s)
  return false

def Pass (ctx : Context) (files : List Modules.File) : Prop :=
  ∃ r last, Reads ctx files r ∧ Executes r last ∧ Delivered r last

theorem sound {ctx files} (h : check ctx files = true) : Pass ctx files := by
  unfold check at h
  split at h
  next => contradiction
  next r seen =>
    split at h
    next => contradiction
    next s done => exact ⟨r,s,parsed seen,executed done,delivered h⟩

theorem strict {helper files} :
    Read.graph ⟨.script true,helper⟩ files = Read.graph ⟨.script false,helper⟩ files := by
  cases files with
  | nil => rfl
  | cons root rest =>
    exact congrArg (fun tokens : Option Tokens => do
      guard (decide (Modules.fileFormat root.name = some Modules.Format.javascript))
      let ts ← tokens
      Read.resolve ⟨.script false,helper⟩ root ts rest)
      (Runtime.tokenize_strict root.source)

theorem both {helper files} (h : check ⟨.script false,helper⟩ files = true) :
    ∀ strictMode, Pass ⟨.script strictMode,helper⟩ files := by
  intro mode
  apply sound
  cases mode with
  | false => exact h
  | true =>
    unfold check
    rw [strict]
    exact h

theorem failed_probe {ctx files} (h : probe ctx files = some false) :
    ∃ r last, Reads ctx files r ∧ Executes r last ∧
      last.reports = [ModuleDynamic.assertionFailed] ∧ ¬ Delivered r last := by
  unfold probe at h
  obtain ⟨r,seen,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨last,done,h⟩ := Assign.bind_some_iff.mp h
  split at h
  next => contradiction
  next =>
    obtain ⟨_,bad,_⟩ := Assign.bind_some_iff.mp h
    have eq := ModuleTree.allowed bad
    exact ⟨r,last,parsed seen,executed done,failure eq,disjoint eq⟩

end JsProof.Test262.ModuleThen
