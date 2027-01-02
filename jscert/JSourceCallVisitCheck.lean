import JSourceCallVisitScan

/-!
An unsupported source has no policy verdict. For a supported tree,
approval gives the return value and refusal supplies a concrete probe.
The chosen address counter supplies JSCert labels to the probe.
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

inductive Decision where
  | unsupported
  | approved (result : Flow.Val)
  | refused (probe : Probe)

def check (accepts : Rule) (n : Nat) (x : Flow.Val) (s : Flow.World)
    (text : CallTree.Text) : Decision :=
  match CallTree.parse text with
  | none => .unsupported
  | some q =>
    match scan accepts n q x s with
    | none => .approved (value x q)
    | some p => .refused p

variable {accepts : Rule} {a : Probe}

theorem unsupported_iff :
    check accepts n x s text = .unsupported ↔ Rejected text := by
  rw [check,← CallTree.none_iff]
  cases CallTree.parse text with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some q => cases h : scan accepts n q x s <;> simp [h]

theorem approved_iff :
    check accepts n x s text = .approved y ↔
      ∃ q, CallTree.parse text = some q ∧
        Flow.Runs (Flow.system (moduleFor q) (permission accepts)) (program q x) s (.ok y) s := by
  rw [check]
  cases CallTree.parse text with
  | none => simp
  | some q =>
    simp [scan_iff n]
    cases h : scan accepts n q x s <;> simp [eq_comm]

theorem refused_iff :
    check accepts n x s text = .refused a ↔
      ∃ q, CallTree.parse text = some q ∧ scan accepts n q x s = some a := by
  rw [check]
  cases CallTree.parse text with
  | none => simp
  | some q => cases h : scan accepts n q x s <;> simp [h]

theorem blocked_iff :
    (∃ a, check accepts n x s text = .refused a) ↔
      ∃ q, CallTree.parse text = some q ∧
        ∀ reply t, ¬ Flow.Runs (Flow.system (moduleFor q) (permission accepts))
          (program q x) s reply t := by
  constructor
  · rintro ⟨a,bad⟩
    obtain ⟨q,parsed,failed⟩ := refused_iff.mp bad
    exact ⟨q,parsed,(no_run_iff n).mpr ⟨a,failed⟩⟩
  · rintro ⟨q,parsed,noRun⟩
    obtain ⟨a,failed⟩ := (no_run_iff n).mp noRun
    exact ⟨a,refused_iff.mpr ⟨q,parsed,failed⟩⟩

theorem approved_execution (cfg : Input) (entry : Nested.Entry st cx n x) :
    check accepts n x s text = .approved y ↔
      ∃ q e, CallTree.parse text = some q ∧ CallTree.compile text = some e ∧
        Authorized cfg st cx e n q x s (permission accepts) (.ok y) s := by
  rw [approved_iff]
  constructor
  · rintro ⟨q,parsed,ran⟩
    exact ⟨q,_,parsed,compiled parsed,
      (authorized_iff cfg entry parsed (compiled parsed) _ _ _ _).mp ran⟩
  · rintro ⟨q,e,parsed,code,h⟩
    exact ⟨q,parsed,(authorized_iff cfg entry parsed code _ _ _ _).mpr h⟩

theorem refused_execution (cfg : Input) (entry : Nested.Entry st cx n x)
    (failed : check accepts n x s text = .refused a) :
    ∃ q e post, CallTree.parse text = some q ∧ CallTree.compile text = some e ∧
      Nested.ReturnsAt cfg st cx e post (value x q) ∧ Linked q n x post a.owner ∧
      Flow.Visits (Flow.expand (moduleFor q)) (program q x) s a.request a.state ∧
      accepts a.request a.state = false ∧
      ∀ reply t, ¬ Flow.Runs (Flow.system (moduleFor q) (permission accepts))
        (program q x) s reply t := by
  obtain ⟨q,parsed,bad⟩ := refused_iff.mp failed
  obtain ⟨mem,no,hit⟩ := first_failure bad
  obtain ⟨post,ready⟩ := evaluate cfg entry (parse_iff.mp parsed).2
  exact ⟨q,_,post,parsed,compiled parsed,ready.returns,present ready (member.mp mem).1,
    hit,no,(no_run_iff n).mpr ⟨a,bad⟩⟩

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.unsupported_iff
#print axioms JsProof.JSCert.Source.CallVisit.approved_iff
#print axioms JsProof.JSCert.Source.CallVisit.refused_iff
#print axioms JsProof.JSCert.Source.CallVisit.blocked_iff
#print axioms JsProof.JSCert.Source.CallVisit.approved_execution
#print axioms JsProof.JSCert.Source.CallVisit.refused_execution
