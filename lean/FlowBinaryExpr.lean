import FlowBinaryCalls

/-!
Lower every operator expression to a Flow plan. The group and closed
eval forms use the already parsed child in the same world. Direct eval
here admits no declarations, directives or open-ended string compilation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}

def expr (strict : Bool) : BinaryScript.Expr → Term
  | .literal v => value v
  | .name x => readName x
  | .property x member => next (readName x) fun v => atom (getField member v)
  | .object fields => object fields
  | .closure c => func c
  | .immediate trace k c => immediate trace k c
  | .immediateThrow trace v => atom fun h => immediateThrow h trace v
  | .call name => next (readName name) fun target => atom (callFree strict target)
  | .group e | .direct e => expr strict e
  | .stringify e => next (expr strict e) fun receiver => atom (stringify receiver)
  | .unary op e => unaryPlan op e (expr strict e)
  | .binary op x y => combine strict op x (expr strict x) (expr strict y)
  | .invoke ctor method none => invokePlan ctor method none
  | .invoke ctor method (some arg) => next (expr strict arg) fun v => invokePlan ctor method (some v)

theorem expr_matches (strict : Bool) (e : BinaryScript.Expr) :
    Implements sys (expr strict e) (evaluate strict e) := by
  cases e with
  | literal v => exact value_matches v
  | name x => exact read_matches x
  | property x member => exact next_matches (read_matches x) fun v => atom_matches (getField member v)
  | object fields => exact literal_matches fields
  | closure c => exact func_matches c
  | immediate trace k c => exact immediate_matches trace k c
  | immediateThrow trace v => exact atom_matches _
  | call name => exact next_matches (read_matches name) fun v => atom_matches (callFree strict v)
  | group arg | direct arg => exact expr_matches strict arg
  | stringify arg => exact next_matches (expr_matches strict arg) fun x => atom_matches (stringify x)
  | unary op arg => exact unary_matches strict op arg (expr_matches strict arg)
  | binary op x y =>
    exact combine_matches strict op x (expr_matches strict x) (expr_matches strict y)
  | invoke ctor method arg =>
    cases arg with
    | none => exact invoke_matches ctor method none
    | some x => exact next_matches (expr_matches strict x) fun v =>
        invoke_matches ctor method (some v)
termination_by structural e

theorem expr_iff : Flow.Runs sys (expr strict e) h r t ↔ evaluate strict e h = some (r,t) :=
  expr_matches strict e

theorem expr_trace :
    Flow.VM.Trace expansion (Flow.VM.start (expr strict e) h) (Flow.VM.start (.done r) t) ↔
      evaluate strict e h = some (r,t) :=
  Flow.VM.execution_iff.trans expr_iff

theorem unknown (absent : evaluate strict e h = none) : ¬ Flow.Runs sys (expr strict e) h r t :=
  Implements.missing (expr_matches strict e) absent

theorem numeric_iff {op : Binary} :
    Flow.Runs sys (expr strict (.binary (.numeric op) left right)) h (.ok v) t ↔
    ∃ a s b w, Flow.Runs sys (expr strict left) h (.ok a) s ∧
      Flow.Runs sys (expr strict right) s (.ok b) w ∧ Calculated op w a b (.ok v,t) :=
  operands_iff

theorem strict_reference {name : String}
    (absent : BinaryScript.lookup h name = none)
    (ran : Flow.Runs sys (expr true right) h (.ok v) t) :
    Flow.Runs sys (expr true (.binary .set (.name name) right)) h (.error .referenceError) t :=
  expr_iff.mpr (set_strict_failure absent (expr_iff.mp ran))

end JsProof.Test262.BinaryComposition
