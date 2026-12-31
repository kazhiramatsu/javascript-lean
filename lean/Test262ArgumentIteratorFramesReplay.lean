import Test262ArgumentIteratorFramesAssembly
import Test262ReplayFragments
import Lean.Elab.Term

/-! Proposals are computed outside the trusted kernel. Even the bound
on the loop is checked against the proved list of invoked bodies. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ArgumentIteratorFrames.Replay
open Lean Meta

def attempts (q : Actuals) : List Body → MetaM Lean.Expr
  | [] => pure (mkApp (mkConst ``empty_calls) (toExpr q))
  | b::bs => do
    let args := ShareCommon.shareCommon (toExpr q)
    let body := ShareCommon.shareCommon (toExpr b)
    let execution ← ReplayFragments.prove (mkApp2 (mkConst ``invoke) args body) (toExpr (some true))
    return mkAppN (mkConst ``more_calls) #[args,body,toExpr bs,execution,← attempts q bs]

def prove : Program → MetaM Lean.Expr
  | [] => pure (mkConst ``empty_groups)
  | g::gs => do
    let loop ← ReplayFragments.prove (mkApp (mkConst ``order) (toExpr g.bodies.length)) (toExpr true)
    let step ← attempts g.args g.bodies
    let foreign ← ReplayFragments.prove (mkApp2 (mkConst ``probe)
      (toExpr g.args.unpack) (toExpr g.other)) (toExpr true)
    return ShareCommon.shareCommon <| mkAppN (mkConst ``more_groups)
      #[toExpr g.args,toExpr g.bodies,toExpr g.other,toExpr gs,loop,step,foreign,← prove gs]

def compile (body : String) : MetaM Lean.Expr := do
  let .ok ts := lexAll body | throwError "unsupported argument iterator tokens"
  let some p := parse ts | throwError "invalid argument iterator program"
  prove p

end JsProof.Test262.ArgumentIteratorFrames.Replay
