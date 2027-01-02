import FlowArrayFromCellsRepeat

/-! Expected exceptions require the mapper phase and the exact freshly
recorded error object. Unsupported actions, wrong phases, and failed
checks cannot transfer control to the next call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCellsComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate)
open Flow (Runs)
open Objects (ObjectId Key Calls)
open Values (Datum)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells
open GeneratorMeta (V key)
variable {p : IteratorCells.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum} {ys : Elements}
open Flow.Linear.Query (eval then_iff require_iff)

def after (p : IteratorCells.Program) (out : IteratorCells.End) : Code Unit Memory :=
  insist (!out.heap.extra.bad) <|
    if p.throws then insist (error out) (.done out.heap)
    else match out.status with
      | .normal (.object id) =>
        (insist (decide (out.phase = .complete)) (conforms out.heap id p)).bind fun _ =>
          match p.post with
          | none => .done out.heap
          | some (n,v,ys) => second out.heap n v ys
      | _ => .blocked "copy did not produce an object"

theorem after_eq (p : IteratorCells.Program) (out : IteratorCells.End) :
    eval (after p out) = finish p out := by
  rw [after,Flow.Linear.Query.test,finish]
  apply Flow.Linear.continue_eq
  intro
  by_cases throws : p.throws = true
  · rw [ite_eq_left throws,ite_eq_left throws,Flow.Linear.Query.test]
    rfl
  · rw [ite_eq_right throws,ite_eq_right throws]
    cases out.status with
    | normal x =>
      cases x with
      | object id =>
        have test : eval (insist (decide (out.phase = .complete)) (conforms out.heap id p)) =
            guard (decide (out.phase = .complete) && normalize out.heap id p) :=
          as_guard (by rw [require_iff,conforms_iff,Bool.and_eq_true])
        rw [Flow.Linear.Query.bind,test]
        apply Flow.Linear.continue_eq
        intro
        cases p.post with
        | none => rfl
        | some triple =>
          obtain ⟨n,v,ys⟩ := triple
          exact second_eq _ n v ys
      | _ => rfl
    | _ => rfl

def execute (p : IteratorCells.Program) : Code Unit Memory :=
  (setup p).bind fun h => (copy p h).bind (after p)

def Checked (p : IteratorCells.Program) (t : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (execute p) ()) (Flow.VM.start (.done t) ())

theorem checked_iff : Checked p t ↔ Complete t p := by
  rw [Checked,Flow.VM.execution_iff,execute,Runs.bind_iff]
  constructor
  · rintro ⟨first,⟨⟩,ready,more⟩
    rw [← Flow.VM.execution_iff,Flow.Linear.Query.trace,setup_eq] at ready
    obtain ⟨result,⟨⟩,made,seen⟩ := Runs.bind_iff.mp more
    rw [← Flow.VM.execution_iff,Flow.Linear.Query.trace,after_eq] at seen
    exact ⟨first,result,ready,copy_iff.mp made,copied (copy_iff.mp made),seen,finished seen⟩
  · rintro ⟨first,result,ready,made,_,seen,_⟩
    rw [← setup_eq,← Flow.Linear.Query.trace,Flow.VM.execution_iff] at ready
    rw [← after_eq,← Flow.Linear.Query.trace,Flow.VM.execution_iff] at seen
    exact ⟨first,(),ready,Runs.bind_iff.mpr ⟨result,(),copy_iff.mpr made,seen⟩⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.helper = helpers ∧ ∃ t, Checked p t

theorem pass_iff {helpers strict : Bool} {effective : String} :
    Pass helpers strict effective ↔ IteratorCells.Pass helpers strict effective :=
  ⟨fun ⟨ts,p,l,r,h,t,ran⟩ => ⟨ts,p,l,r,h,t,checked_iff.mp ran⟩,
    fun ⟨ts,p,l,r,h,t,ran⟩ => ⟨ts,p,l,r,h,t,checked_iff.mpr ran⟩⟩

theorem passBoth {helpers : Bool} {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.accept helpers = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  pass_iff.mpr (IteratorCells.passBoth bind comment lex read checked mode)

end JsProof.Test262.IteratorCellsComposition
