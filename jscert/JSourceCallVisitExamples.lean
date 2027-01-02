import JSourceCallVisitCheck

/-!
A shorter tree can have the same visible return and a different policy
result. A second example rejects only a reset test where the parameter
is exactly false, including the test reached after the loop update.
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

open Pipe (keep produce)
open CallTree (exampleTree exampleText)

def withoutThird : Rule
  | .invoke id _ _, _ => id != 3
  | _, _ => true

def beforeReset : Rule
  | .iterate _ _ _, world =>
    match Flow.Env.find "x" world.frames with
    | some ⟨_,.direct (.primitive (.flag false)),_⟩ => false
    | _ => true
  | _, _ => true

def lastChild (n : Nat) (x : Flow.Val) : Event :=
  ⟨2,⟨n+7,n+9,Pipe.reset,[x]⟩⟩

def shorter : CallTree.Text := .call keep.text [.call produce.text []]

theorem discard_refused (n : Nat) (x : Flow.Val) (s : Flow.World) :
    check withoutThird n x s exampleText =
      .refused ⟨lastChild n x,.invoke 3 .undef [x],s⟩ := by
  rw [check,example_parsed]
  rfl

theorem shorter_parsed :
    CallTree.parse shorter = some (.call keep [.call produce []]) := by kernel_rfl

theorem same_value (n : Nat) (x : Flow.Val) (s : Flow.World) :
    CallTree.compare exampleText shorter = some .equivalent ∧
    check withoutThird n x s shorter = .approved (Flow.flag true) ∧
    check withoutThird n x s exampleText ≠ .approved (Flow.flag true) := by
  refine ⟨CallTree.same_output,?_,?_⟩
  · rw [check,shorter_parsed]
    rfl
  · rw [discard_refused]
    intro eq
    cases eq

theorem undefined_ok (n : Nat) (s : Flow.World) :
    check beforeReset n .undef s exampleText = .approved (Flow.flag true) := by
  rw [check,example_parsed]
  rfl

theorem updated_refused (n : Nat) (s : Flow.World) :
    check beforeReset n (Flow.flag true) s exampleText =
      .refused ⟨lastChild n (Flow.flag true),Param.request true false,
        Param.state (localState s .undef) (Flow.flag false)⟩ := by
  rw [check,example_parsed]
  rfl

theorem update_seen (cfg : Input) (entry : Nested.Entry st cx n (Flow.flag true)) (s : Flow.World) :
    ∃ post, Nested.ReturnsAt cfg st cx (expression exampleTree) post (Flow.flag true) ∧
      Linked exampleTree n (Flow.flag true) post (lastChild n (Flow.flag true)) ∧
      Flow.Visits (Flow.expand (moduleFor exampleTree)) (program exampleTree (Flow.flag true)) s
        (Param.request true false) (Param.state (localState s .undef) (Flow.flag false)) ∧
      ∀ reply t, ¬ Flow.Runs (Flow.system (moduleFor exampleTree) (permission beforeReset))
        (program exampleTree (Flow.flag true)) s reply t := by
  obtain ⟨q,e,post,parsed,compiled,result,link,seen,_,blocked⟩ :=
    refused_execution cfg entry (updated_refused n s)
  have tree := Option.some.inj (parsed.symm.trans example_parsed)
  subst q
  rw [selected parsed compiled] at result
  exact ⟨post,result,link,seen,blocked⟩

theorem invalid (accepts : Rule) (n : Nat) (x : Flow.Val) (s : Flow.World) :
    check accepts n x s (.call keep.text [.input,.call "unrecognized" []]) = .unsupported := by
  apply unsupported_iff.mpr
  exact .operand (.tail _ (.head _)) (.unsupported (by kernel_rfl))

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.discard_refused
#print axioms JsProof.JSCert.Source.CallVisit.shorter_parsed
#print axioms JsProof.JSCert.Source.CallVisit.same_value
#print axioms JsProof.JSCert.Source.CallVisit.undefined_ok
#print axioms JsProof.JSCert.Source.CallVisit.updated_refused
#print axioms JsProof.JSCert.Source.CallVisit.update_seen
#print axioms JsProof.JSCert.Source.CallVisit.invalid
