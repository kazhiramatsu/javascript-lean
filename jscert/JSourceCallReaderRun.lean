import JSourceCallReaderExamples

/-! Execution witnesses from actual expression text. The throw-free
strict subset returns a value on each accepted input. Reading the
arguments records the order and both evaluated values, including
the second value that the body does not use. -/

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

theorem no_arguments (cfg : Input) :
    ∃ post, Returns cfg F.state_initial_0 Binding.caller omitted post .undef ∧
      (∀ out, Executes cfg F.state_initial_0 Binding.caller omitted out ↔
        out.val = normalOut post.val undef) ∧
      Allocation post.val 6 ∧
      Property.readOwn post.val (ArgObject.addr 4) (.string StringBox.name) =
        some (ArgObject.size 0) := by
  obtain ⟨post,done,run,all,_⟩ := actual cfg global missing
  exact ⟨post,run,all,done.counter,done.argc⟩

theorem receiver (cfg : Input) (entry : Nested.Entry st cx n x) :
    ∃ post, Returns cfg st cx pass post x ∧
      (∀ out, Executes cfg st cx pass out ↔ out.val = DefaultCall.answer post x) ∧
      Allocation post.val (n + 5) ∧
      Property.readOwn post.val (ArgObject.addr (n+3)) (.string (ByteIndex.digits 0)) =
        some (.fresh x) := by
  obtain ⟨post,done,run,all,_⟩ := actual cfg entry sent
  exact ⟨post,run,all,done.counter,done.argument (j := 0) rfl⟩

theorem ordered (cfg : Input) :
    ∃ post, Returns cfg F.state_initial_0 Binding.caller many post (Flow.flag true) ∧
      (∀ out, Executes cfg F.state_initial_0 Binding.caller many out ↔
        out.val = DefaultCall.answer post (Flow.flag true)) ∧
      (∀ v, Returns cfg F.state_initial_0 Binding.caller many post v ↔ v = Flow.flag true) ∧
      Allocation post.val 16 ∧
      Property.readOwn post.val (ArgObject.addr 6) (.string StringBox.name) =
        some (ArgObject.size 0) ∧
      Property.readOwn post.val (ArgObject.addr 11) (.string (ByteIndex.digits 0)) =
        some (.fresh (.object 21)) ∧
      Property.readOwn post.val (ArgObject.addr 14) (.string StringBox.name) =
        some (ArgObject.size 2) ∧
      Property.readOwn post.val (ArgObject.addr 14) (.string (ByteIndex.digits 0)) =
        some (.fresh (Flow.flag true)) ∧
      Property.readOwn post.val (ArgObject.addr 14) (.string (ByteIndex.digits 1)) =
        some (.fresh (Flow.flag false)) := by
  obtain ⟨post,done,run,all,only⟩ := actual cfg global nested
  have first := done.records _ (List.Mem.head _)
  have second := done.records _ (List.Mem.tail _ (List.Mem.head _))
  refine ⟨post,run,all,fun v => (only post v).trans ?_,done.counter,
    first.length,second.argument (j := 0) rfl,done.argc,done.argument (j := 0) rfl,
    done.argument (j := 1) rfl⟩
  exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

theorem normalized (cfg : Input) :
    alternative ≠ equivalent ∧
    (∀ out, Executes cfg F.state_initial_0 Binding.caller alternative out ↔
      Executes cfg F.state_initial_0 Binding.caller equivalent out) ∧
    ∃ post, Returns cfg F.state_initial_0 Binding.caller alternative post (Flow.flag false) ∧
      Nested.spelling (getObj post.val (WithStmt.pointer 1).val) =
        (Binding.origin Param.constantFalse).val := by
  have code : compile alternative = compile equivalent := by rw [compile,compile,identical]
  obtain ⟨post,done,run,_⟩ := actual cfg global accepted_variant
  exact ⟨by decide,fun out => by rw [Executes,Executes,code],post,run,done.outer.spelling⟩

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.no_arguments
#print axioms JsProof.JSCert.Source.CallReader.receiver
#print axioms JsProof.JSCert.Source.CallReader.ordered
#print axioms JsProof.JSCert.Source.CallReader.normalized
