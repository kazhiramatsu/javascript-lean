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

/-- For a continuation that discards the preceding result, keep only
the normal branch. The generic abort rule handles the other completions.
This is the complement of Sequence.Abrupt on the actual result slot. -/
def normalCompletion (r : E .t_res) : Prop :=
  (r.val.atN 0).tag = "restype_normal"

/-- The interpreter builds a fresh String wrapper (JsInterpreter.v 1055–1064).
The five projections in the source rule do not characterize the entire object.
In particular they cannot exclude an arbitrary prior property or internal slot. -/
def stringBox (s : E .t_string) : E .t_object :=
  F.object_with_primitive_value_2
    (F.object_with_get_own_property_2 (F.object_new_2 F.prealloc_string_proto_0 F.lit13)
      F.builtin_get_own_prop_string_0) s

def canonicalStringBox (s : E .t_string) (obj : E .t_object) : Prop :=
  obj = stringBox s

theorem box_unique {s a b} (ha : canonicalStringBox s a) (hb : canonicalStringBox s b) :
    a = b := ha.trans hb.symm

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
