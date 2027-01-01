import FlowDynamicSourcePhase

/-! Entering the import expression, calling a conversion method and
    issuing a host request are three separate effects. An abrupt string
    conversion never reaches the request, but does enter the expression. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicSourceComposition
open DynamicSource (Host Loaded Phase Response Operand Script Conversion Rejects calls requests)
open ModuleDynamic (Argument Cause)
open Flow.Linear (effect fetch machine)
open Flow (Runs)

structure Journal where
  entered : Bool := false
  calls : List String := []
  sent : List (Phase × String) := []

inductive Stage where
  | dormant
  | conversion
  | requested

def stage (log : Journal) : Stage :=
  if log.entered then (if log.sent.isEmpty then .conversion else .requested) else .dormant

abbrev Code := Flow.Linear.Code Journal

def enter : Code Unit := .read fun s =>
  if s.entered then .blocked "repeated import" else .write {s with entered := true} (.done ())

def call (key : String) (result : Argument) : Code Argument := .read fun s =>
  .write {s with calls := s.calls ++ [key]} (.done result)

def convert : Operand → Argument → Code Argument
  | .literal,.string path => .done (.string path)
  | .literal,.object _ => .blocked "literal specifier expected"
  | .returns key path,_ => call key (.string path)
  | .raises key msg,_ => call key (.object msg)

def request : Argument → Code Cause
  | .object msg => .done (.conversion msg)
  | .string path => .read fun s =>
    .write {s with sent := s.sent ++ [(.source,path)]} <|
      (source none).bind fun
        | .reject cause => .done cause
        | .fulfill _ => .blocked "expected a source phase rejection"

def issue (op : Operand) (arg : Argument) : Code (Argument × Cause) :=
  enter.bind fun _ => (convert op arg).bind fun actual =>
    (request actual).bind fun c => .done (actual,c)

def expected (op : Operand) (arg : Argument) : Journal :=
  ⟨true,calls op,requests arg⟩

def cause : Argument → Cause
  | .string _ => .noSource
  | .object msg => .conversion msg

def Issued (op : Operand) (arg : Argument) (c : Cause) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (issue op arg) {})
    (Flow.VM.start (.done (arg,c)) (expected op arg))

theorem issued_iff {op : Operand} {arg : Argument} {c : Cause} :
    Issued op arg c ↔ Conversion op arg (calls op) ∧ cause arg = c := by
  rw [Issued,Flow.Linear.trace_iff]
  constructor
  · intro done
    cases op <;> cases arg <;> cases done
    · exact ⟨.literal,rfl⟩
    · exact ⟨.returns,rfl⟩
    · exact ⟨.raises,rfl⟩
  · rintro ⟨valid,rfl⟩
    cases valid <;> rfl

theorem dormant : stage {} = .dormant := rfl

theorem entered {op : Operand} {arg : Argument} {c : Cause} (_ : Issued op arg c) :
    stage (expected op arg) ≠ .dormant := by
  cases arg <;> intro bad <;> cases bad

theorem abrupt {op : Operand} {msg : Values.Text} {c : Cause}
    (issued : Issued op (.object msg) c) :
    ∃ key, op = .raises key msg ∧ expected op (.object msg) = ⟨true,[key],[]⟩ ∧
      stage (expected op (.object msg)) = .conversion ∧ c = .conversion msg := by
  obtain ⟨valid,rfl⟩ := issued_iff.mp issued
  cases valid
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem requested {op : Operand} {path : String} {c : Cause}
    (issued : Issued op (.string path) c) :
    stage (expected op (.string path)) = .requested ∧
    (expected op (.string path)).sent = [(.source,path)] ∧
    c = .noSource ∧ c.name = some "SyntaxError" := by
  obtain ⟨_,rfl⟩ := issued_iff.mp issued
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.DynamicSourceComposition
