import Test262ModuleBindingsRun

/-!
Source-bound synchronous module initialization. For a program
without assertions the observation is successful linking and normal
evaluation, including declaration instantiation and any property writes.
The same rule covers the empty hashbang module.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings
open Values

open Objects

def replay (files : List Modules.File) : Option World := do
  let entry :: _ := files | none
  let ps ← Read.graph files
  ModuleEffects.complete model ps entry.name

def check (files : List Modules.File) : Bool := (replay files).isSome

def Pass (files : List Modules.File) : Prop :=
  ∃ root tail ps s, files = root :: tail ∧ Read.graph files = some ps ∧
    ModuleEffects.Evaluated model ps root.name s

theorem sound {files} (ok : check files = true) : Pass files := by
  cases files with
  | nil => cases ok
  | cons entry rest =>
    unfold check at ok
    cases result : replay (entry::rest) with
    | none => rw [result] at ok; cases ok
    | some s =>
      unfold replay at result
      change (Read.graph (entry::rest) >>= _) = _ at result
      obtain ⟨ps,parsed,ran⟩ := Assign.bind_some_iff.mp result
      exact ⟨entry,rest,ps,s,rfl,parsed,ModuleEffects.complete_sound model ran⟩

-- A raw test receives no harness. The hashbang extension is valid
-- here only when it leaves the module with no executable statements.
def emptyHashbang : List Modules.File → Bool
  | [file] =>
    match bytes file.source with
    | '#'::'!'::'\n'::_ => decide (Read.lex file.source = some [])
    | _ => false
  | _ => false

def rawCheck (files : List Modules.File) := emptyHashbang files && check files

def RawPass (files : List Modules.File) : Prop :=
  Pass files ∧ ∃ file rest, files = [file] ∧ bytes file.source = '#'::'!'::'\n'::rest ∧
    Runtime.Lex.Scanned false true rest []

theorem raw_sound {files} (ok : rawCheck files = true) : RawPass files := by
  obtain ⟨empty,passed⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨sound passed,?_⟩
  unfold emptyHashbang at empty
  split at empty
  next f =>
    split at empty
    next rest eq =>
      have h : Read.lex f.source = some [] := of_decide_eq_true empty
      unfold Read.lex Read.payload at h
      rw [eq] at h
      exact ⟨f,rest,rfl,eq,Runtime.Lex.scan_sound h⟩
    next => contradiction
  next => contradiction

end JsProof.Test262.ModuleBindings
