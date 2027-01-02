import FlowEvalResultProbe
import FlowEvalCollect
import FlowSeries
import Test262EvalResultSequence

/-!
Declare all outer variables before the first initializer. A fresh
allocation for a wrapper or ordinary object is retained across writes,
including those that generate no assertion. The execution split below
takes place after preparation and never re-instantiates the suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalResultComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalResult (Slot State Control Site)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {strings caller strict del : Bool} {x : Slot}
  {v w : V} {c : EvalResult.Completion}


open EvalResult (Operand Command Observation Probe)
variable {rhs : Operand} {cmds xs ys : List Command} {os : List Observation} {p : Probe}

def reserve : Command → Code State Unit
  | .declare x _ => declare x false
  | _ => .done ()

def prepare := Flow.Series.compile reserve

theorem prepare_eq (s : State) (cmds : List Command) :
    store (prepare cmds) s = EvalResult.prepare s cmds := by
  induction cmds generalizing s with
  | nil => rfl
  | cons cmd rest ih =>
    change store ((reserve cmd).bind fun _ => prepare rest) s = _
    cases cmd with
    | declare x rhs =>
      rw [EvalResult.prepare,reserve,store_then,declare_eq]
      exact continue_eq ih
    | _ => exact ih s

theorem prepare_iff :
    Trace (prepare cmds) s () t ↔ EvalResult.prepare s cmds = some t := by
  rw [Trace,store_trace,prepare_eq]

theorem prepare_append :
    Trace (prepare (xs ++ ys)) s () t ↔ ∃ u, Trace (prepare xs) s () u ∧ Trace (prepare ys) u () t :=
  Flow.Series.trace_append

def operand : Operand → Code State V
  | .value a => atom a
  | .new object => .read fun s =>
    .write {s with objects := s.objects ++ [object]} (.done (.object s.objects.length))

theorem operand_eq (rhs : Operand) (s : State) :
    effect (operand rhs) s = rhs.eval s := by
  cases rhs with
  | new _ => rfl
  | value a =>
    rw [operand,atom_eq,Operand.eval]
    cases a.eval s <;> rfl

def put (x : Slot) (rhs : Operand) := (operand rhs).bind (assign x)

theorem put_eq (s : State) (x : Slot) (rhs : Operand) :
    store (put x rhs) s = EvalResult.put s x rhs := by
  rw [put,store_bind,operand_eq,EvalResult.put]
  apply continue_eq
  rintro ⟨v,t⟩
  exact assign_eq ..

def silent (x : Slot) (rhs : Operand) : Code State (List Observation) :=
  (put x rhs).bind fun _ => .done []

theorem silent_iff : Trace (silent x rhs) s os t ↔
    EvalResult.put s x rhs = some t ∧ os = [] := by
  rw [silent,then_iff]
  constructor
  · rintro ⟨_,write,last⟩
    obtain ⟨rfl,rfl⟩ := done_iff.mp last
    exact ⟨(put_eq ..).symm.trans (store_trace.mp write),rfl⟩
  · rintro ⟨eq,rfl⟩
    exact ⟨_,store_trace.mpr ((put_eq ..).trans eq),done_iff.mpr ⟨rfl,rfl⟩⟩

def step (strings caller : Bool) : Command → Code State (List Observation)
  | .declare _ none => .done []
  | .declare name (some rhs) | .set name rhs => silent name rhs
  | .test p => (probe strings caller p).bind fun o => .done [o]

theorem logged : Trace (step strings caller (.test p)) s os t ↔
    ∃ o, EvalResult.Probed strings caller p s o t ∧ os = [o] := by
  rw [step,bind_iff]
  constructor
  · rintro ⟨_,_,act,last⟩
    obtain ⟨rfl,rfl⟩ := done_iff.mp last
    exact ⟨_,probe_iff.mp act,rfl⟩
  · rintro ⟨_,ok,rfl⟩
    exact ⟨_,_,probe_iff.mpr ok,done_iff.mpr ⟨rfl,rfl⟩⟩

def execute (strings caller : Bool) := EvalCollect.run (step strings caller)

theorem sequence_iff : Trace (execute strings caller cmds) s os t ↔
    EvalResult.Sequence strings caller s cmds os t := by
  constructor
  · induction cmds generalizing os s with
    | nil =>
      intro run
      obtain ⟨rfl,rfl⟩ := EvalCollect.nil.mp run
      exact .done
    | cons x xs ih =>
      intro run
      obtain ⟨_,_,_,act,tail,rfl⟩ := EvalCollect.cons.mp run
      cases x with
      | declare name rhs =>
        cases rhs with
        | none =>
          obtain ⟨rfl,rfl⟩ := done_iff.mp act
          exact .bare (ih tail)
        | some v =>
          obtain ⟨eq,rfl⟩ := silent_iff.mp act
          exact .declared eq (ih tail)
      | set _ _ =>
        obtain ⟨eq,rfl⟩ := silent_iff.mp act
        exact .assigned eq (ih tail)
      | test _ =>
        obtain ⟨_,eq,rfl⟩ := logged.mp act
        exact .test eq (ih tail)
  · intro ran
    induction ran with
    | done => exact EvalCollect.nil.mpr ⟨rfl,rfl⟩
    | bare _ ih => exact EvalCollect.cons.mpr ⟨[],_,_,done_iff.mpr ⟨rfl,rfl⟩,ih,rfl⟩
    | declared h _ ih | assigned h _ ih =>
      exact EvalCollect.cons.mpr ⟨[],_,_,silent_iff.mpr ⟨h,rfl⟩,ih,rfl⟩
    | test h _ ih =>
      exact EvalCollect.cons.mpr ⟨_,_,_,logged.mpr ⟨_,h,rfl⟩,ih,rfl⟩

theorem append : Trace (execute strings caller (xs ++ ys)) s os t ↔
    ∃ left mid right, Trace (execute strings caller xs) s left mid ∧
      Trace (execute strings caller ys) mid right t ∧ os = left ++ right :=
  EvalCollect.append

end JsProof.Test262.EvalResultComposition
