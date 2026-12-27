import Test262KeyedTableCommands

/-!
Full-body contract for strict and sloppy Scripts. Class bodies are always
strict. The accepted outer statements neither perform an unresolvable
write nor observe top-level this or use any other mode-dependent behavior.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

def execute (s : State) : List Command → Option State
  | [] => some s
  | cmd::more => do execute (← run s cmd) more

inductive Steps : State → List Command → State → Prop
  | nil : Steps s [] s
  | next : Step s t cmd → Steps t rest z → Steps s (cmd::rest) z

def Program.run (p : Program) : Option State := do
  let s ← prepare p.cls
  execute s p.commands

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (z : State) := ∃ s, Prepared s p.cls ∧ Steps s p.commands z

variable {h z : State} {cmds : List Command} {p : Program}

theorem steps_iff : execute h cmds = some z ↔ Steps h cmds z := by
  constructor
  · intro ok
    induction cmds generalizing h with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .next (step_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next first _ rest => exact repack (step_iff.mpr first) rest

theorem run_iff : p.run = some z ↔ Passed p z := by
  constructor
  · intro ok
    obtain ⟨_,ready,ran⟩ := unpack ok
    exact ⟨_,prepare_iff.mp ready,steps_iff.mp ran⟩
  · rintro ⟨_,ready,ran⟩
    exact repack (prepare_iff.mpr ready) (steps_iff.mpr ran)

theorem check_iff : p.both = true ↔ ∃ z, Passed p z := by
  rw [Program.both]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem Passed.unique (a : Passed p h) (b : Passed p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.KeyedTable
