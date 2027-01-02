import ReplayBasis
import Test262TypedRABProbe
import Test262TypedRABProbeSingle
import Test262TypedRABAt
import Test262TypedRABLocateStage
import Test262IteratorAt
import Test262IteratorSearch
import FlowResizeAtFile
import FlowResizeAtDirectFile
import FlowResizeLocateTypedFile
import FlowResizeSearchFile
import FlowResizeProbeFile
import FlowResizeProbeSingleFile
import Test262ReplayFragments

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

open Lean Meta ReplayFragments in
elab "iteratorSearchSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × IteratorSearch.Case) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    if line.trimAsciiStart.startsWith "for" && !pending.isEmpty then
      let text := String.intercalate "\n" pending.reverse
      if let some c := IteratorSearch.read text then
        parts := parts.push (text,c)
        pending := []
    pending := line :: pending
  let text := String.intercalate "\n" pending.reverse
  let some c := IteratorSearch.read text | throwError "unsupported iteratorSearch loop {parts.size}"
  parts := parts.push (text,c)
  let ty := mkConst ``IteratorSearch.Case
  let reader := mkConst ``IteratorSearch.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let mut tail := toExpr ([] : List IteratorSearch.Case)
  let mut all := mkConst ``IteratorSearch.Staged.empty
  for (_,x) in parts.reverse do
    let loop := toExpr x
    let ok ← prove (mkApp (mkConst ``IteratorSearch.Case.check) loop) (toExpr true)
    all := mkApp4 (mkConst ``IteratorSearch.Staged.cons) loop tail ok all
    tail := mkApp3 (mkConst ``List.cons [.zero]) ty loop tail
  return mkApp5 (mkConst ``IteratorSearch.Staged.Certificate.mk)
    (toExpr source) root tail (← prove items tail) all

open Lean Meta ReplayFragments in
elab "iteratorAtSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × IteratorAt.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := IteratorAt.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete iteratorAt statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := IteratorAt.read raw | throwError "incomplete iteratorAt tail"
    parts := parts.pop.push (raw,item)
  let some p := IteratorAt.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported iteratorAt layout"
  let ty := mkConst ``IteratorAt.Piece
  let reader := mkConst ``IteratorAt.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``IteratorAt.Program) program
  let parsed ← prove (mkApp (mkConst ``IteratorAt.grouped) items) target
  let tested ← prove (mkApp (mkConst ``IteratorAt.verify) program) (toExpr true)
  return mkApp5 (mkConst ``IteratorAt.Staged.Certificate.mk)
    (toExpr source) root program parsed tested

open Lean Meta ReplayFragments in
elab "typedRABAtSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × TypedRABAt.Piece) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABAt.read raw | continue
    parts := parts.push (raw,item)
    pending := []
  unless pending.isEmpty do
    let some (last,_) := parts.back? | throwError "no complete typedRABAt statement"
    let raw := last ++ "\n" ++ String.intercalate "\n" pending.reverse
    let some item := TypedRABAt.read raw | throwError "incomplete typedRABAt tail"
    parts := parts.pop.push (raw,item)
  let some p := TypedRABAt.grouped (parts.toList.map Prod.snd) |
    throwError "unsupported typedRABAt layout"
  let ty := mkConst ``TypedRABAt.Piece
  let reader := mkConst ``TypedRABAt.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABAt.Program) program
  let parsed ← prove (mkApp (mkConst ``TypedRABAt.grouped) items) target
  let tested ← prove (mkApp (mkConst ``TypedRABAt.verify) program) (toExpr true)
  return mkApp5 (mkConst ``TypedRABAt.Staged.Certificate.mk)
    (toExpr source) root program parsed tested

open Lean Meta ReplayFragments in
elab "typedRABProbeSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut parts : Array (String × IteratorSearch.Case) := #[]
  let mut pending : List String := []
  for line in source.splitOn "\n" do
    if line.trimAsciiStart.startsWith "for" && !pending.isEmpty then
      let text := String.intercalate "\n" pending.reverse
      if let some c := TypedRABProbe.read text then
        parts := parts.push (text,c)
        pending := []
    pending := line :: pending
  let text := String.intercalate "\n" pending.reverse
  let some c := TypedRABProbe.read text | throwError "unsupported typedRABProbe loop {parts.size}"
  parts := parts.push (text,c)
  let ty := mkConst ``IteratorSearch.Case
  let reader := mkConst ``TypedRABProbe.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let mut tail := toExpr ([] : List IteratorSearch.Case)
  let mut all := mkConst ``IteratorSearch.Staged.empty
  for (_,x) in parts.reverse do
    let loop := toExpr x
    let ok ← prove (mkApp (mkConst ``IteratorSearch.Case.check) loop) (toExpr true)
    all := mkApp4 (mkConst ``IteratorSearch.Staged.cons) loop tail ok all
    tail := mkApp3 (mkConst ``List.cons [.zero]) ty loop tail
  return mkApp5 (mkConst ``TypedRABProbe.Staged.Certificate.mk)
    (toExpr source) root tail (← prove items tail) all

elab "typedRABProbeSingleSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABProbe.lexAll body | throwError "unsupported typedRABProbeSingle token"
  let some p := TypedRABProbe.Single.parse ts | throwError "unsupported typedRABProbeSingle script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

open Lean Meta TypedRABLocate TypedRABLocate.Staged ReplayFragments in
elab "typedRABLocateSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABLocate.read raw | continue
    if let .close := item.raw then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some ⟨.close,false⟩ := TypedRABLocate.read last |
    throwError "incomplete typedRABLocate command after {parts.size} slices"
  parts := parts.push (last,⟨.close,false⟩)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported typedRABLocate layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``TypedRABLocate.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABLocate.Script) program
  let parse ← prove (mkApp (mkConst ``TypedRABLocate.grouped) items) target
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
        let test := mkApp2 (mkConst ``TypedRABLocate.run) ctx state
        let num ← prove (mkApp2 test (toExpr false) query) (toExpr true)
        let big ← prove (mkApp2 test (toExpr true) query) (toExpr true)
        pure (state,mkApp5 (mkConst ``Staged.observe) ctx state query num big)
    steps := steps.push (state,next,token,valid)
    state := next
  let mut complete := mkApp2 (mkConst ``Staged.stop) ctx state
  let mut tail := toExpr ([] : List (IteratorStable.Action Query))
  let actionTy := mkApp (mkConst ``IteratorStable.Action) (mkConst ``TypedRABLocate.Query)
  for (s,t,a,ok) in steps.reverse do
    complete := mkAppN (mkConst ``Staged.more) #[ctx,s,t,a,tail,ok,← mkEqRefl t,complete]
    tail := mkApp3 (mkConst ``List.cons [.zero]) actionTy a tail
  let ran := mkApp3 (mkConst ``Staged.checked) program init complete
  return mkApp5 (mkConst ``Staged.Certificate.mk) (toExpr source) root program parse ran
