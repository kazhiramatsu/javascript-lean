import ReplayBasis
import Test262IteratorLocateStage
import Test262ReplayFragments
import FlowResizeLocateFile

/-! Isolate the large resizable-buffer searches from the unrelated
    callback and typed-array machines. Each equality still goes through
    the kernel, including both scalar interpretations of each query. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta IteratorLocate IteratorLocate.Staged ReplayFragments in
elab "iteratorLocateSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := IteratorLocate.read raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := IteratorLocate.read last |
    throwError "incomplete iteratorLocate command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported iteratorLocate layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``IteratorLocate.read
  let root ← treeWith joinText source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``IteratorLocate.Script) program
  let parse ← prove (mkApp (mkConst ``IteratorLocate.grouped) items) target
  let init ← prove (mkApp (mkConst ``Staged.ready) program) (toExpr true)
  let ctx := toExpr p.setup.views
  let mut state := mkApp (mkConst ``IteratorStable.empty) (toExpr p.setup.initial)
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for action in p.actions do
    let token := toExpr action
    let (next,valid) ← match action with
      | .mutate m => do
        let valid ← prove (mkApp3 (mkConst ``Staged.step) ctx state token) (toExpr true)
        pure (mkApp2 (mkConst ``IteratorStable.Mutation.apply) state (toExpr m),valid)
      | .observe q => do
        let query := toExpr q
        let test := mkApp2 (mkConst ``IteratorLocate.run) ctx state
        let num ← prove (mkApp2 test (toExpr false) query) (toExpr true)
        let big ← prove (mkApp2 test (toExpr true) query) (toExpr true)
        pure (state,mkApp5 (mkConst ``Staged.observe) ctx state query num big)
    steps := steps.push (state,next,token,valid)
    state := next
  let mut complete := mkApp2 (mkConst ``Staged.stop) ctx state
  let mut tail := toExpr ([] : List (IteratorStable.Action Query))
  let actionTy := mkApp (mkConst ``IteratorStable.Action) (mkConst ``IteratorLocate.Query)
  for (s,t,a,ok) in steps.reverse do
    complete := mkAppN (mkConst ``Staged.more) #[ctx,s,t,a,tail,ok,← mkEqRefl t,complete]
    tail := mkApp3 (mkConst ``List.cons [.zero]) actionTy a tail
  let ran := mkApp3 (mkConst ``Staged.checked) program init complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ran
