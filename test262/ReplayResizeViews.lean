import ReplayBasis
import Test262TypedRABWindowStage
import Test262TypedRABResultStage
import Test262TypedRABViewsStage
import FlowTypedRABViewsFile
import FlowTypedRABResultFile
import FlowResizeWindowFile
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta TypedRABViews TypedRABViews.Staged ReplayFragments in
elab "typedRABViewsSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABViews.read raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := TypedRABViews.read last |
    throwError "incomplete typedRABViews command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported typedRABViews layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``TypedRABViews.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABViews.Script) program
  let parse ← prove (mkApp (mkConst ``TypedRABViews.grouped) items) target
  let init ← prove (mkApp (mkConst ``Staged.ready) program) (toExpr true)
  let ctx := program
  let mut state := mkApp (mkConst ``IteratorStable.empty) (toExpr p.body.setup.initial)
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for action in p.body.actions do
    let token := toExpr action
    let (next,valid) ← match action with
      | .mutate m => do
        let valid ← prove (mkApp3 (mkConst ``Staged.step) ctx state token) (toExpr true)
        pure (mkApp2 (mkConst ``IteratorStable.Mutation.apply) state (toExpr m),valid)
      | .observe _ => do
        let valid ← prove (mkApp3 (mkConst ``Staged.step) ctx state token) (toExpr true)
        pure (state,valid)
    steps := steps.push (state,next,token,valid)
    state := next
  let mut complete := mkApp2 (mkConst ``Staged.stop) ctx state
  let mut tail := toExpr ([] : List (IteratorStable.Action Query))
  let actionTy := mkApp (mkConst ``IteratorStable.Action) (mkConst ``TypedRABViews.Query)
  for (s,t,a,ok) in steps.reverse do
    complete := mkAppN (mkConst ``Staged.more) #[ctx,s,t,a,tail,ok,← mkEqRefl t,complete]
    tail := mkApp3 (mkConst ``List.cons [.zero]) actionTy a tail
  let ran := mkApp3 (mkConst ``Staged.checked) program init complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ran

open Lean Meta TypedRABWindow TypedRABWindow.Staged ReplayFragments in
elab "typedRABWindowSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABWindow.read raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := TypedRABWindow.read last |
    throwError "incomplete typedRABWindow command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported typedRABWindow layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``TypedRABWindow.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABWindow.Script) program
  let parse ← prove (mkApp (mkConst ``TypedRABWindow.grouped) items) target
  let init ← prove (mkApp (mkConst ``TypedRABWindow.ready) program) (toExpr true)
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
        let test := mkApp2 (mkConst ``Query.accept) ctx state
        let num ← prove (mkApp2 test (toExpr false) query) (toExpr true)
        let big ← prove (mkApp2 test (toExpr true) query) (toExpr true)
        pure (state,mkApp5 (mkConst ``Staged.observe) ctx state query num big)
    steps := steps.push (state,next,token,valid)
    state := next
  let mut complete := mkApp2 (mkConst ``Staged.stop) ctx state
  let mut tail := toExpr ([] : List (IteratorStable.Action Query))
  let actionTy := mkApp (mkConst ``IteratorStable.Action) (mkConst ``TypedRABWindow.Query)
  for (s,t,a,ok) in steps.reverse do
    complete := mkAppN (mkConst ``Staged.more) #[ctx,s,t,a,tail,ok,← mkEqRefl t,complete]
    tail := mkApp3 (mkConst ``List.cons [.zero]) actionTy a tail
  let ran := mkApp3 (mkConst ``Staged.checked) program init complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ran

open Lean Meta TypedRABResult TypedRABResult.Staged ReplayFragments in
elab "typedRABResultSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABResult.read raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := TypedRABResult.read last |
    throwError "incomplete typedRABResult command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported typedRABResult layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``TypedRABResult.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABResult.Script) program
  let parse ← prove (mkApp (mkConst ``TypedRABResult.grouped) items) target
  let init ← prove (mkApp (mkConst ``Staged.ready) program) (toExpr true)
  let ctx := program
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
        let binding ← prove (mkApp2 (mkConst ``Staged.binding) ctx query) (toExpr true)
        let test := mkApp2 (mkConst ``TypedRABResult.run) (toExpr p.setup.views) state
        let num ← prove (mkApp2 test (toExpr false) query) (toExpr true)
        let big ← prove (mkApp2 test (toExpr true) query) (toExpr true)
        pure (state,mkApp6 (mkConst ``Staged.observe) ctx state query binding num big)
    steps := steps.push (state,next,token,valid)
    state := next
  let mut complete := mkApp2 (mkConst ``Staged.stop) ctx state
  let mut tail := toExpr ([] : List (IteratorStable.Action Query))
  let actionTy := mkApp (mkConst ``IteratorStable.Action) (mkConst ``TypedRABResult.Query)
  for (s,t,a,ok) in steps.reverse do
    complete := mkAppN (mkConst ``Staged.more) #[ctx,s,t,a,tail,ok,← mkEqRefl t,complete]
    tail := mkApp3 (mkConst ``List.cons [.zero]) actionTy a tail
  let ran := mkApp3 (mkConst ``Staged.checked) program init complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ran
