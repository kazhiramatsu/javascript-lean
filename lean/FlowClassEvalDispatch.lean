import FlowClassEvalStep

/-!
There is a single eval site for each driver. Check contextual grammar
before executing the marker statement. The selected eval context and
the lexical context captured by a returned arrow are separate values.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FieldFlow
open Values Objects FieldEval
open Flow (Plan Runs)

variable {s : Setup} {p : Payload} {point : Point} {α : Type}

def leaf (s : Setup) (ctx : Context) (l : Leaf) : Step p Product :=
  match l.eval s ctx with
  | none => .blocked "unsupported field eval leaf"
  | some d => pure (.data d)

def term (s : Setup) (ctx : Context) : Term → Step p Product
  | .immediate l => leaf s ctx l
  | .arrow l => pure (.closure (Scope.lexical (.binding ctx)).thisContext l)

def evaluate (s : Setup) (p : Payload) (point : Point) : Step p Product :=
  .read fun
    | true => .blocked "field eval marker already written"
    | false =>
      match ok : checkSyntax p.context p.code with
      | some why => .done (.syntaxError point why ((syntax_iff _ _ _).mp ok))
      | none => .write p.code.write (term s p.context p.code.term)

def call (s : Setup) : Product → Step p Product
  | .data _ => reject
  | .closure ctx body => leaf s ctx body

def expand (s : Setup) (p : Payload) : Flow.Expansion Bool Request (Reply p Product)
  | .eval point => evaluate s p point
  | .invoke product => call s product

abbrev machine (s : Setup) (p : Payload) := Flow.plain (expand s p)

def fresh (v : Option (Reply p α)) : Operation p α
  | false => v
  | true => none

def eval (point : Point) : Step p Product := .send (.eval point)

def invoke (v : Product) : Step p Product := .send (.invoke v)

theorem blocked {sys : System p} {why : String} {b t : Bool} {r : Reply p α} :
    Runs sys (.blocked why) b r t ↔ none = some r ∧ r.flag = t :=
  ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩

theorem leaf_iff (ctx : Context) (l : Leaf) :
    Realizes (machine s p) (leaf s ctx l)
      (fun b => do let d ← l.eval s ctx; return .normal (.data d) b) := by
  intro b r t
  dsimp only [leaf]
  cases l.eval s ctx with
  | none => exact blocked
  | some d => exact realizes_pure _

theorem term_iff (ctx : Context) (body : Term) :
    Realizes (machine s p) (term s ctx body)
      (fun b => do let v ← result s ctx body; return .normal v b) := by
  cases body with
  | arrow => exact realizes_pure _
  | immediate l =>
    intro b r t
    rw [term,leaf_iff]
    dsimp only [result]
    cases l.eval s ctx <;> rfl

theorem eval_iff :
    Realizes (machine s p) (eval point) (fresh (FieldEval.perform s p point)) := by
  apply realizes_send (free := fun _ => trivial)
  intro b r t
  change Runs (machine s p) (evaluate s p point) b r t ↔ _
  rw [evaluate,Runs.read_iff]
  cases b with
  | true => exact blocked
  | false =>
    dsimp only [fresh,FieldEval.perform]
    split
    · rename_i why ok
      split
      · rename_i other hit
        cases Option.some.inj (ok.symm.trans hit)
        exact done_iff
      · rename_i hit; cases ok.symm.trans hit
    · rename_i ok
      split
      · rename_i _ hit; cases ok.symm.trans hit
      · rw [Runs.write_iff]
        exact term_iff _ _

theorem invoke_iff (v : Product) :
    Realizes (machine s p) (invoke v) (v.call s p) := by
  apply realizes_send (free := fun _ => trivial)
  cases v with
  | data => exact realizes_reject
  | closure ctx body => exact leaf_iff ctx body

theorem eval_rejected {why : Feature} :
    (∃ out, Flow.VM.Trace (expand s p) (Flow.VM.start (eval point) false)
      (Flow.VM.start (.done out) false) ∧ out.rejected = some (point,why)) ↔
        Violation p.context p.code why := by
  rw [← perform_error (setup := s) (site := point)]
  constructor
  · rintro ⟨r,run,stopped⟩
    exact ⟨r,((realizes_trace eval_iff).mp run).1,stopped⟩
  · rintro ⟨r,run,stopped⟩
    exact ⟨r,(realizes_trace eval_iff).mpr ⟨run,(Reply.rejection stopped).2⟩,stopped⟩

end JsProof.Test262.Classes.FieldFlow
