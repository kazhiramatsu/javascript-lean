import ReplayBasis
import Test262TemporalHalfPoint
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "temporalHalfPointSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some parts := TemporalHalfPoint.chunks body
    | throwError "invalid half-unit token"
  let some p := TemporalHalfPoint.assemble (parts.toList.map Prod.snd)
    | throwError "invalid half-unit program"
  let ty := mkConst ``TemporalHalfPoint.Tokens
  let reader := mkConst ``TemporalHalfPoint.read
  let root ← treeWith joinText body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let program := ShareCommon.shareCommon (toExpr p)
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TemporalHalfPoint.Program) program
  let parsed ← prove (mkApp (mkConst ``TemporalHalfPoint.assemble) items) target
  let snap := mkApp4 (mkConst ``TemporalHalfPoint.Snapshot.mk)
    (toExpr body) root program parsed
  let shape ← prove (mkApp (mkConst ``TemporalHalfPoint.shape) program) (toExpr true)
  let family := toExpr p.family
  let back := toExpr p.since
  let mut env : TemporalPrecision.Env TemporalRound.Point := []
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for s in p.steps do
    let some next := TemporalHalfPoint.advance p.family p.since env s
      | throwError "invalid half-unit statement at index {steps.size}"
    let code := toExpr s
    let lhs := mkApp4 (mkConst ``TemporalHalfPoint.advance) family back (toExpr env) code
    let good ← prove lhs (toExpr (some next))
    steps := steps.push (toExpr env,code,toExpr next,good)
    env := next
  let mut ok := mkApp3 (mkConst ``TemporalHalfPoint.stop) family back (toExpr env)
  let ty := mkConst ``TemporalHalfPoint.Instruction
  let mut tail := mkApp (mkConst ``List.nil [.zero]) ty
  for (before,code,after,good) in steps.reverse do
    ok := mkAppN (mkConst ``TemporalHalfPoint.next) #[family,back,before,code,after,tail,good,ok]
    tail := mkApp3 (mkConst ``List.cons [.zero]) ty code tail
  let accepted := mkApp3 (mkConst ``TemporalHalfPoint.complete) program shape ok
  return ShareCommon.shareCommon <| mkApp3 (mkConst ``TemporalHalfPoint.Certificate.mk)
    (toExpr body) snap accepted
