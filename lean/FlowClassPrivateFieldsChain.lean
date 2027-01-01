import FlowClassPrivateFieldsCommand
import FlowRun

/-! Command boundaries retain both the heap and the lexical holder. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateFields.FieldFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {a : Address}

def commands (c : Chain) (a : Address) (b : Binding) : List Command → ProgramStep Binding
  | [] => .done b
  | cmd::rest => (command c a b cmd).bind fun next => commands c a next rest

def Evaluates (c : Chain) (a : Address) (s : State) (xs : List Command) (z : State) :=
  Flow.VM.Trace expand (Flow.VM.start (commands c a s.holder xs) s.heap)
    (Flow.VM.start (.done z.holder) z.heap)

variable {c : Chain} {s z : State} {xs ys : List Command}

theorem commands_iff {b b'} :
    Flow.Runs machine (commands c a b xs) h b' t ↔ Runs c a ⟨h,b⟩ xs ⟨t,b'⟩ := by
  induction xs generalizing h b with
  | nil =>
    constructor
    · intro ran
      cases ran
      exact .done _
    · intro ran
      cases ran
      exact .done ..
  | cons x xs ih =>
    rw [commands,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,last⟩
      exact .next (command_iff.mp first) (ih.mp last)
    · intro ran
      cases ran with
      | @next _ _ mid _ _ first last =>
        obtain ⟨_,_⟩ := mid
        exact ⟨_,_,command_iff.mpr first,ih.mpr last⟩

theorem evaluate_iff : Evaluates c a s xs z ↔ Runs c a s xs z :=
  Flow.VM.execution_iff.trans commands_iff

theorem append_iff : Evaluates c a s (xs ++ ys) z ↔
    ∃ m, Evaluates c a s xs m ∧ Evaluates c a m ys z := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro ran
      exact ⟨s,evaluate_iff.mpr (.done _),ran⟩
    · rintro ⟨_,first,last⟩
      cases evaluate_iff.mp first
      exact last
  | cons x xs ih =>
    constructor
    · intro ran
      cases evaluate_iff.mp ran with
      | next first rest =>
        obtain ⟨_,left,right⟩ := ih.mp (evaluate_iff.mpr rest)
        exact ⟨_,evaluate_iff.mpr (.next first (evaluate_iff.mp left)),right⟩
    · rintro ⟨_,left,right⟩
      cases evaluate_iff.mp left with
      | next first rest =>
        exact evaluate_iff.mpr (.next first (evaluate_iff.mp
          (ih.mpr ⟨_,evaluate_iff.mpr rest,right⟩)))

def chain (c : Chain) : ProgramStep Unit :=
  (install c.layout).bind fun a =>
  (commands c a none c.steps).bind fun _ => .done ()

theorem chain_iff :
    Flow.Runs machine (chain c) ClassPrivateBase.standard () t ↔ Connected c t := by
  rw [chain,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,started,more⟩
    obtain ⟨_,_,ran,last⟩ := Flow.Runs.bind_iff.mp more
    cases last
    exact ⟨_,_,_,install_iff.mp started,commands_iff.mp ran⟩
  · rintro ⟨_,_,_,ready,ran⟩
    exact ⟨_,_,install_iff.mpr ready,Flow.Runs.bind_iff.mpr
      ⟨_,_,commands_iff.mpr ran,.done ..⟩⟩

end JsProof.Test262.ClassPrivateFields.FieldFlow
