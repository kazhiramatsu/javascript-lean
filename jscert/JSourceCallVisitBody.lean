import JSourceCallVisitLoop

/-!
Record a reset after executing its actual command prefix. Writes and
the final return change no request set. A loop request carries the
parameter frame seen by the corresponding test.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallVisit
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open CallTree
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
variable {q r : Code} {args more : List Code}
  {left right text : CallTree.Text} {sources : List CallTree.Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}
variable {id : Nat} {subject : Flow.Val} {vs : List Flow.Val} {op : Flow.Request}
  {jump : Bool} {cmd : Param.Command} {cmds : List Param.Command}

open Flow (Visits Request)

def Test (s : Flow.World) (x : Flow.Val) (jump : Bool) (op : Request) (t : Flow.World) :=
  op = Param.request jump false ∧
    (t = Param.state s x ∨ Flow.truth x = true ∧ t = Param.state s (Flow.flag false))

def Command (s : Flow.World) (x : Flow.Val) (cmd : Param.Command)
    (op : Request) (t : Flow.World) :=
  match cmd with
  | .write _ => False
  | .reset jump => Test s x jump op t

def Tests (s : Flow.World) (x : Flow.Val) (cmds : List Param.Command)
    (op : Request) (t : Flow.World) :=
  ∃ pre jump post, cmds = pre ++ .reset jump :: post ∧ Test s (Param.compute pre x) jump op t

theorem no_tests : ¬ Tests s x [] op t := by
  rintro ⟨pre,_,_,eq,_⟩
  cases pre <;> cases eq

theorem tests_cons :
    Tests s x (cmd :: cmds) op t ↔
      Command s x cmd op t ∨ Tests s (Param.value cmd x) cmds op t := by
  constructor
  · rintro ⟨pre,j,post,eq,seen⟩
    cases pre with
    | nil => cases eq; exact .inl seen
    | cons a pre => cases eq; exact .inr ⟨pre,j,post,rfl,seen⟩
  · rintro (first|⟨pre,j,post,eq,seen⟩)
    · cases cmd with
      | write => exact False.elim first
      | reset jump => exact ⟨[],jump,cmds,rfl,first⟩
    · subst cmds
      exact ⟨cmd :: pre,j,post,rfl,seen⟩

theorem command :
    Visits (Flow.expand m) (Flow.exec m (Param.flow cmd)) (Param.state s x) op t ↔
      Command s x cmd op t := by
  cases cmd with
  | reset j => exact reset
  | write bit =>
    constructor
    · intro h; cases h; rename_i h; cases h; rename_i h; cases h
    · exact False.elim

theorem instructions :
    Visits (Flow.expand m) (Flow.execList m (Param.instructions cmds)) (Param.state s x) op t ↔
      Tests s x cmds op t := by
  induction cmds generalizing x with
  | nil =>
    constructor
    · intro h; cases h; rename_i h; cases h
    · exact fun h => False.elim (no_tests h)
  | cons cmd cmds ih =>
    change Visits _ (Flow.execList m (Param.flow cmd :: Param.instructions cmds)) _ _ _ ↔ _
    rw [Flow.execList,at_action (Param.exec_one m [] s x cmd).erase,command,ih,tests_cons]

theorem procedure :
    Visits (Flow.expand m) (Flow.Act.finishCall (Flow.execList m (Param.instructions cmds)))
      (Param.state s x) op t ↔ Tests s x cmds op t := by
  rw [Flow.Act.finishCall,at_bind (Param.exec_all m s x cmds),instructions]
  exact or_iff_left no_done

def localState (s : Flow.World) (subject : Flow.Val) : Flow.World := ⟨s.heap,[],subject⟩

theorem inside :
    Visits (Flow.expand m) (Flow.functionBody m (Pipe.decl i p) subject vs) s op t ↔
      Tests (localState s subject) (GuardInput.actual vs) p.cmds op t := by
  rw [Flow.functionBody,at_frame]
  cases vs <;> exact procedure (s := localState s subject) (cmds := p.cmds)

theorem site (row : Pipe.Row m cs i p) :
    Visits (Flow.expand m) (Flow.call m (Pipe.label i) vs subject) s op t ↔
      op = .invoke (i+1) subject vs ∧ t = s ∨
      Tests (localState s subject) (GuardInput.actual vs) p.cmds op t := by
  rw [Flow.call,row.name]
  change Visits _ (.send _) _ _ _ ↔ _
  rw [at_send,Flow.expand,row.code]
  exact or_congr Iff.rfl inside

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.no_tests
#print axioms JsProof.JSCert.Source.CallVisit.tests_cons
#print axioms JsProof.JSCert.Source.CallVisit.command
#print axioms JsProof.JSCert.Source.CallVisit.instructions
#print axioms JsProof.JSCert.Source.CallVisit.procedure
#print axioms JsProof.JSCert.Source.CallVisit.inside
#print axioms JsProof.JSCert.Source.CallVisit.site
