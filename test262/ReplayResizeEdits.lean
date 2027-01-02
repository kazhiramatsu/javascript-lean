import ReplayBasis
import Test262IteratorFillResize
import Test262IteratorResizeEditStage
import Test262IteratorSavedSliceStage
import Test262IteratorResizeSlice
import Test262ReplayFragments
import FlowResizeEditFile
import FlowResizeBorrowedSliceFile
import FlowResizeSavedSliceFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "iteratorFillResizeSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × IteratorFillResize.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    if line.trimAsciiStart.startsWith "for" && !pending.isEmpty then
      let text := String.intercalate "\n" pending.reverse
      if let some c := IteratorFillResize.read text then
        parts := parts.push (text,c)
        pending := []
    pending := line :: pending
  let text := String.intercalate "\n" pending.reverse
  let some c := IteratorFillResize.read text | throwError "unsupported iteratorFillResize loop {parts.size}"
  parts := parts.push (text,c)
  let ty := mkConst ``IteratorFillResize.Piece
  let reader := mkConst ``IteratorFillResize.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let mut xs : Array IteratorFillResize.Case := #[]
  for (_,item) in parts do
    if let .loop c := item then xs := xs.push c
  let loops := toExpr xs.toList
  let pieces := mkApp (mkConst ``IteratorFillResize.Staged.pieces) loops
  let tested ← prove (mkApp (mkConst ``IteratorFillResize.verify) loops) (toExpr true)
  return mkApp5 (mkConst ``IteratorFillResize.Staged.Certificate.mk)
    (toExpr source) root loops (← prove items pieces) tested

open Lean Meta IteratorResizeEdit IteratorResizeEdit.Staged ReplayFragments in
elab "iteratorResizeEditSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := IteratorResizeEdit.readPiece raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := IteratorResizeEdit.readPiece last |
    throwError "incomplete iteratorResizeEdit command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported iteratorResizeEdit layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``IteratorResizeEdit.readPiece
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``IteratorResizeEdit.Script) program
  let parse ← prove (mkApp (mkConst ``IteratorResizeEdit.grouped) items) target
  let init ← prove (mkApp (mkConst ``Script.ready) program) (toExpr true)
  let ctx := toExpr p.context
  let mut ok := mkApp2 (mkConst ``Staged.checked) program init
  for big in [false,true] do
    let mode := toExpr big
    let mut packet := IteratorResizeEdit.begin p.context
    let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
    for action in p.commands do
      let token := toExpr action
      let state := toExpr packet
      let some next := IteratorResizeEdit.step p.context big packet action |
        throwError "unsupported iteratorResizeEdit step {steps.size} (big={big})"
      let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Packet) (toExpr next)
      let good ← prove (mkApp4 (mkConst ``IteratorResizeEdit.step) ctx mode state token) target
      steps := steps.push (state,toExpr next,token,good)
      packet := next
    let mut complete := mkApp3 (mkConst ``Staged.stop) ctx mode (toExpr packet)
    let mut tail := toExpr ([] : List IteratorResizeEdit.Command)
    for (a,b,item,good) in steps.reverse do
      complete := mkAppN (mkConst ``Staged.more) #[ctx,mode,a,b,item,tail,good,complete]
      tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``IteratorResizeEdit.Command) item tail
    ok := mkApp ok complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ok

open Lean Meta IteratorSavedSlice IteratorSavedSlice.Staged ReplayFragments in
elab "iteratorSavedSliceSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := IteratorSavedSlice.read raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := IteratorSavedSlice.read last |
    throwError "incomplete iteratorSavedSlice command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported iteratorSavedSlice layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``IteratorSavedSlice.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``IteratorSavedSlice.Script) program
  let parse ← prove (mkApp (mkConst ``Staged.grouped) items) target
  let init ← prove (mkApp (mkConst ``IteratorSavedSlice.ready) program) (toExpr true)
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
  let actionTy := mkApp (mkConst ``IteratorStable.Action) (mkConst ``IteratorSavedSlice.Query)
  for (s,t,a,ok) in steps.reverse do
    complete := mkAppN (mkConst ``Staged.more) #[ctx,s,t,a,tail,ok,← mkEqRefl t,complete]
    tail := mkApp3 (mkConst ``List.cons [.zero]) actionTy a tail
  let ran := mkApp3 (mkConst ``Staged.checked) program init complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ran

open Lean Meta ReplayFragments in
elab "iteratorResizeSliceSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × IteratorResizeSlice.Case) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    if line.trimAsciiStart.startsWith "for" && !pending.isEmpty then
      let text := String.intercalate "\n" pending.reverse
      if let some c := IteratorResizeSlice.read text then
        parts := parts.push (text,c)
        pending := []
    pending := line :: pending
  let text := String.intercalate "\n" pending.reverse
  let some c := IteratorResizeSlice.read text | throwError "unsupported iteratorResizeSlice loop {parts.size}"
  parts := parts.push (text,c)
  let ty := mkConst ``IteratorResizeSlice.Case
  let reader := mkConst ``IteratorResizeSlice.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let mut tail := toExpr ([] : List IteratorResizeSlice.Case)
  let mut all := mkConst ``IteratorResizeSlice.Staged.empty
  for (_,x) in parts.reverse do
    let loop := toExpr x
    let ok ← prove (mkApp (mkConst ``IteratorResizeSlice.Case.check) loop) (toExpr true)
    all := mkApp4 (mkConst ``IteratorResizeSlice.Staged.cons) loop tail ok all
    tail := mkApp3 (mkConst ``List.cons [.zero]) ty loop tail
  return mkApp5 (mkConst ``IteratorResizeSlice.Staged.Certificate.mk)
    (toExpr source) root tail (← prove items tail) all
