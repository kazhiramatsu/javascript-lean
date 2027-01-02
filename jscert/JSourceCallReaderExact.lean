import JSourceCallReaderBinding
import JSourceCallTreeSyntaxExact

/-! The translated JSCert syntax recovers exactly the tokens. Accepted
strings can differ in whitespace and directive quotes. No other token
changes are hidden, including changes inside unused operands. -/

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

theorem expression_iff (cfg : Input) (first : read left = some q) (second : read right = some r) :
    (CallTree.expression q).val = (CallTree.expression r).val ↔ lex left = lex right := by
  rw [canonical_iff first second]
  constructor
  · intro equal
    have valid := (read_iff.mp first).valid
    have other := (read_iff.mp second).valid
    have raw := (CallTree.recover cfg).1 q valid r other equal
    exact Option.some.inj (((CallTree.complete.1 q valid).symm.trans
      (congrArg CallTree.parse raw)).trans (CallTree.complete.1 r other))
  · rintro rfl
    rfl

theorem compile_exact (cfg : Input) (first : compile left = some e)
    (second : compile right = some f) :
    e.val = f.val ↔ lex left = lex right := by
  obtain ⟨q,a,rfl⟩ := compile_iff.mp first
  obtain ⟨r,b,rfl⟩ := compile_iff.mp second
  exact expression_iff cfg (read_iff.mpr a) (read_iff.mpr b)

theorem exact_call (cfg : Input) {xs : List Code}
    (ok : read s = some (.call p xs)) (code : compile s = some e) :
    e.val = Invoke.syntaxTree p.cmds (Binding.origin (moduleText p.cmds)) (CallTree.operands xs) ∧
    (((e.val.atN 0).atN 2).atN 1) = (Binding.origin (moduleText p.cmds)).val ∧
    (e.val.atN 1).args = (CallTree.operands xs).map Subtype.val := by
  have input := read_iff.mp ok
  have selected := (compile_iff.mpr ⟨.call p xs,input,rfl⟩).symm.trans code
  rw [← Option.some.inj selected,← (canonical_call.mp input.canonical).1]
  exact ⟨CallTree.call_code cfg input.valid,CallTree.call_origin cfg input.valid,
    CallTree.call_operands cfg input.valid⟩

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.expression_iff
#print axioms JsProof.JSCert.Source.CallReader.compile_exact
#print axioms JsProof.JSCert.Source.CallReader.exact_call
