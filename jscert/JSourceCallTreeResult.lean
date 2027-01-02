import JSourceCallTreeExecution

/-!
The normal result is forced for every typed outcome. A read of the
final heap can inspect the arguments and the return value of any call,
including a call whose value the outer body never uses.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

def Runs (cfg : Input) (st : St) (cx : Ctx) (e : E .t_expr) (after : St) (y : Flow.Val) :=
  ∃ out, Execution.Derives cfg (.expr st cx e out) ∧ out.val = DefaultCall.answer after y

theorem Evaluated.iff (h : Evaluated cfg st cx n q x after) (other : St) (y : Flow.Val) :
    Runs cfg st cx (expression q) other y ↔ other = after ∧ y = value x q :=
  DefaultCall.observed (e := expression q) h.response other y

theorem Evaluated.all (h : Evaluated cfg st cx n q x after) (out : Out) :
    Execution.Derives cfg (.expr st cx (expression q) out) ↔
      out.val = DefaultCall.answer after (value x q) :=
  h.response.iff rfl

theorem Evaluated.ran (h : Evaluated cfg st cx n q x after) :
    Runs cfg st cx (expression q) after (value x q) :=
  (h.iff _ _).mpr ⟨rfl,rfl⟩

theorem Evaluated.returns (h : Evaluated cfg st cx n q x after) :
    Nested.ReturnsAt cfg st cx (expression q) after (value x q) := by
  obtain ⟨out,run,_⟩ := h.ran
  exact ⟨⟨out,run⟩,h.all⟩

theorem Evaluated.outer (h : Evaluated cfg st cx n (.call p args) x after) :
    Record after.val (callSite n x p args) :=
  h.records _ (List.mem_append_right _ (.head _))

theorem Evaluated.argument (h : Evaluated cfg st cx n (.call p args) x after)
    (hit : args[j]? = some q) :
    Property.readOwn after.val (ArgObject.addr (endArgs (n+2) args + 1))
      (.string (ByteIndex.digits j)) = some (.fresh (value x q)) :=
  h.outer.argument (CallTree.argument x hit)

theorem Evaluated.argc (h : Evaluated cfg st cx n (.call p args) x after) :
    Property.readOwn after.val (ArgObject.addr (endArgs (n+2) args + 1))
      (.string StringBox.name) = some (ArgObject.size args.length) := by
  rw [← (lengths x args).2.1]
  exact h.outer.length

theorem Evaluated.missing (h : Evaluated cfg st cx n (.call p []) x after) :
    Runs cfg st cx (expression (.call p [])) after (Param.apply (Param.form p.cmds) .undef) ∧
    Property.readOwn after.val (ArgObject.addr (n+3)) (.string StringBox.name) =
      some (ArgObject.size 0) :=
  ⟨h.ran,h.argc⟩

theorem Evaluated.first (h : Evaluated cfg st cx n (.call p (q :: args)) x after) :
    Runs cfg st cx (expression (.call p (q :: args))) after (p.output (value x q)) ∧
      Recorded after.val (children (n+2) x (q :: args)) :=
  ⟨h.ran,fun a mem => h.records a (List.mem_append_left _ mem)⟩

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.Evaluated.iff
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.all
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.ran
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.returns
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.outer
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.argument
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.argc
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.missing
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.first
