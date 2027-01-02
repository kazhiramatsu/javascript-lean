import JSourceCallReaderExecution

/-! Syntax lists a callee before its operands. Activations appear after
the operands, so their sequence is a permutation with multiplicities.
Every record retains exactly the normalized source of its occurrence. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s src left right : String} {ts rest : Tokens} {q r : Code} {p : Pipe.Package}
  {plan : Surface} {args : List Surface} {fuel : Nat} {cmds : List Param.Command}
variable {cfg : Input} {st post other : St} {cx : Ctx} {n i : Nat}
  {e f : E .t_expr} {x y : Flow.Val} {out : Out}
open CallTree (Site sites terms children declarations)

theorem occurrences (x : Flow.Val) :
    (∀ q n, ((sites n x q).map Site.source).Perm (terms q)) ∧
    (∀ args n, ((children n x args).map Site.source).Perm (declarations args)) := by
  refine CallTree.mutual_induction ?_ ?_ ?_ ?_
  · intro n; exact .nil
  · intro f args ih n
    rw [sites,List.map_append,terms]
    exact List.perm_append_comm.trans ((ih (n+2)).cons f)
  · intro n; exact .nil
  · intro a args first tail n
    rw [CallTree.children,List.map_append,declarations]
    exact (first _).append (tail _)

theorem site (entry : Nested.Entry st cx n x) (ok : read s = some q)
    (run : Returns cfg st cx s post y) {a : Site} (whereAt : a ∈ sites n x q) :
    CallTree.Record post.val a ∧
    Nested.spelling (getObj post.val (WithStmt.pointer a.fn).val) =
      (Binding.origin (moduleText a.source.cmds)).val ∧
    Flow.ModuleResult a.source.text (Param.program a.source.cmds)
      [Param.contract (Param.form a.source.cmds)] := by
  have fact := (outcome entry ok run).2.records a whereAt
  have mem := ((occurrences x).1 q n).mem_iff.mp (List.mem_map_of_mem whereAt)
  obtain ⟨eq,_,checked⟩ := (read_iff.mp ok).function mem
  exact ⟨fact,by rw [fact.spelling,eq],checked⟩

theorem observable (entry : Nested.Entry st cx n x) (ok : read s = some q)
    (run : Returns cfg st cx s post y) (position : p ∈ terms q) :
    ∃ a ∈ sites n x q, a.source = p ∧ CallTree.Record post.val a ∧
      Nested.spelling (getObj post.val (WithStmt.pointer a.fn).val) =
        (Binding.origin (moduleText p.cmds)).val := by
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp (((occurrences x).1 q n).mem_iff.mpr position)
  have facts := site entry ok run mem
  exact ⟨a,mem,rfl,facts.1,facts.2.1⟩

theorem argument (entry : Nested.Entry st cx n x)
    {xs : List Code} (ok : read s = some (.call p xs))
    (run : Returns cfg st cx s post y) (hit : xs[i]? = some q) :
    let env := CallTree.endArgs (n+2) xs
    Property.readOwn post.val (ArgObject.addr (env+1)) (.string (ByteIndex.digits i)) =
      some (.fresh (CallTree.value x q)) ∧
    Property.readOwn post.val (ArgObject.addr (env+1)) (.string StringBox.name) =
      some (ArgObject.size xs.length) :=
  ⟨(outcome entry ok run).2.argument hit,(outcome entry ok run).2.argc⟩

theorem object (entry : Nested.Entry st cx n x) (ok : read s = some q)
    (run : Returns cfg st cx s post (.object i)) :
    x = .object i ∧ IsObj (getObj st.val (loc i)) ∧ getObj post.val (loc i) = getObj st.val (loc i) :=
  CallTree.object_input entry (read_iff.mp ok).parse (CallTree.compiled (read_iff.mp ok).parse)
    ((returns_iff (compiled ok)).mp run)

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.occurrences
#print axioms JsProof.JSCert.Source.CallReader.site
#print axioms JsProof.JSCert.Source.CallReader.observable
#print axioms JsProof.JSCert.Source.CallReader.argument
#print axioms JsProof.JSCert.Source.CallReader.object
