import JFunctions

/-! Routing conditions for the executable fragment of the ES5 relation. -/
namespace JsProof.JSCert.Typed.Execution
open Concrete

/-- A terminating completion first visits the try or loop continuation.
A throw cannot bypass a finally. A break or continue in a for body
must update the saved value and test the loop labels before exiting
(JsInterpreter.v 2237–2264). A divergent result may still propagate. -/
def canPropagate (p : E .t_ext_stat) : Prop :=
  ¬ ((p.val.tag = "stat_try_1" ∧ (p.val.atN 0).tag = "out_ter") ∨
     (p.val.tag = "stat_for_5" ∧ (p.val.atN 3).tag = "out_ter"))

/-- The mode passed to the parser by run_eval (JsInterpreter.v 1969).
Badly formed input or context data cannot select either mode. -/
def evalMode (direct : E .t_bool) (context : E .t_execution_ctx) : Option T := do
  let d ← direct.val.bool?
  let c ← (F.execution_ctx_strict_1 context).val.bool?
  return flag (d && c)

def validEvalFlag (direct : E .t_bool) (context : E .t_execution_ctx)
    (b : E .t_bool) : Prop := evalMode direct context = some b.val

theorem evalMode_unique {direct ctx b b'} (h : validEvalFlag direct ctx b)
    (h' : validEvalFlag direct ctx b') : b = b' :=
  Subtype.ext (Option.some.inj (h.symm.trans h'))

theorem eval_exclusive {cfg direct ctx b b' p} {s : E .t_string}
    (h : validEvalFlag direct ctx b) (h' : validEvalFlag direct ctx b')
    (noParse : parseEntry cfg s.val b.val = some none)
    (parsed : parses cfg s b' p) : False := by
  cases evalMode_unique h h'
  unfold parses at parsed
  rw [noParse] at parsed
  cases Option.some.inj parsed

end JsProof.JSCert.Typed.Execution
