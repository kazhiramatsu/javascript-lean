import ReplayBasis
import Test262TypedRABExhausted
import Test262TypedRABPrototype
import Test262TypedRABRestored
import Test262TypedRABBackward
import Test262TypedRABFloat
import Test262TypedRABProbe
import Test262TypedRABProbeSingle
import Test262TypedRABLength
import Test262TypedRABWindowStage
import Test262TypedRABAt
import Test262TypedRABResultStage
import Test262TypedRABViewsStage
import Test262TypedRABLocateStage
import Test262TypedRABStableStage
import Test262TypedRABAttemptStage
import Test262IteratorFillResize
import Test262IteratorResizeEditStage
import Test262IteratorSavedSliceStage
import Test262IteratorResizeSlice
import Test262IteratorAt
import Test262IteratorFloat
import Test262IteratorSearch
import Test262IteratorRegrowStage
import Test262IteratorResize
import Test262IteratorResizeCallbackStage
import Test262IteratorAttemptStage
import Test262IteratorStableStage
import Test262IteratorLocateStage
import FlowIteratorResizeFile
import FlowIteratorResizeCallbackFile
import FlowIteratorAttemptFile
import FlowTypedRABAttemptFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "iteratorResizeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorResize.lexAll body | throwError "unsupported iteratorResize token"
  let some p := IteratorResize.parse ts | throwError "unsupported iteratorResize script"
  return Lean.toExpr (ts,p)

namespace IteratorReplayFragments
open Lean Meta JsProof.Test262.IteratorFragments

def prove (lhs rhs : Expr) : MetaM Expr := do
  let ty ← mkEq lhs rhs
  let name ← mkAuxLemma [] ty (← mkEqRefl rhs)
  return mkConst name

def tree {α : Type} [ToExpr α] (body : String) (ty read : Expr)
    (parts : Array (String × α)) : MetaM Expr := do
  let mut level : Array (String × Expr) := #[]
  for (text,x) in parts do
    let literal := toExpr text
    let item := toExpr x
    let target := mkApp2 (mkConst ``Option.some [.zero]) ty item
    let checked ← prove (mkApp read literal) target
    let initial := level.isEmpty
    let raw := IteratorFragments.start initial text
    let edge ← prove (mkApp2 (mkConst ``IteratorFragments.start) (toExpr initial) literal) (toExpr raw)
    let leaf := mkAppN (mkConst ``IteratorFragments.single)
      #[ty,read,toExpr initial,toExpr raw,literal,item,checked,edge]
    level := level.push (raw,leaf)
  for _ in [:level.size] do
    if level.size ≤ 1 then break
    let mut next : Array (String × Expr) := #[]
    for i in [:level.size:2] do
      let (a,left) := level[i]!
      if i+1 < level.size then
        let (b,right) := level[i+1]!
        let s := a ++ b
        let edge ← prove (mkApp2 (mkConst ``IteratorFragments.concat) (toExpr a) (toExpr b)) (toExpr s)
        let branch := mkAppN (mkConst ``IteratorFragments.pair)
          #[ty,read,toExpr (i == 0),toExpr a,toExpr b,toExpr s,left,right,edge]
        next := next.push (s,branch)
      else
        next := next.push (a,left)
    level := next
  let some (s,root) := level[0]? | throwError "empty fragment list"
  unless s == body do throwError "fragment source boundary"
  return root

end IteratorReplayFragments

open Lean Meta IteratorRegrow IteratorRegrow.Staged IteratorReplayFragments in
elab "iteratorRegrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut k : IteratorRegrow.Kind := .key
  let mut parts : Array (String × Item) := #[]
  let mut pending : List String := []
  for line in body.splitOn "\n" do
    pending := line :: pending
    unless line.trimAsciiEnd.endsWith ";" || line.trimAsciiEnd.endsWith "}" do continue
    let text := String.intercalate "\n" pending.reverse
    let some item := Staged.read k text | continue
    match item with
    | .finish => continue
    | .forward => k := .entry
    | .consumeValues => k := .value
    | _ => pure ()
    parts := parts.push (text,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .finish := Staged.read k last | throwError "incomplete iteratorRegrow loop"
  parts := parts.push (last,Item.finish)
  let some p := assemble k (parts.toList.map Prod.snd) | throwError "unsupported iteratorRegrow script"
  let kind := toExpr k
  let ty := mkConst ``Item
  let reader := mkApp (mkConst ``Staged.read) kind
  let root ← tree body ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr body) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Program) program
  let checked ← prove (mkApp2 (mkConst ``assemble) kind items) target
  let snapshot := mkApp5 (mkConst ``Snapshot.mk) (toExpr body) kind root program checked
  let enabled ← prove (mkApp (mkConst ``Program.enabled) program) (toExpr true)
  let mut state := mkApp (mkConst ``IteratorResize.written) (toExpr p.initial)
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for cmd in p.commands do
    let next := match cmd with
      | .fill n => mkApp (mkConst ``IteratorResize.written) (toExpr n)
      | .resize n => mkApp2 (mkConst ``IteratorResize.Buffer.after) state (toExpr n)
      | _ => state
    let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``IteratorResize.Buffer) next
    let hit ← prove (mkApp3 (mkConst ``IteratorRegrow.step) program state (toExpr cmd)) target
    steps := steps.push (state,next,toExpr cmd,hit)
    state := next
  let mut complete := mkApp2 (mkConst ``Staged.stop) program state
  let mut tail := toExpr ([] : List IteratorRegrow.Command)
  for (s,t,c,eq) in steps.reverse do
    complete := mkApp7 (mkConst ``Staged.more) program s t c tail eq complete
    tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``IteratorRegrow.Command) c tail
  let ran := mkApp3 (mkConst ``Staged.evaluated) program enabled complete
  return mkApp3 (mkConst ``Certificate.mk) (toExpr body) snapshot ran

open Lean Meta IteratorResizeCallback IteratorResizeCallback.Staged IteratorReplayFragments in
elab "iteratorResizeCallbackSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let first :: blocks := source.splitOn "\nfor" | throwError "missing iteratorResizeCallback body"
  let .ok ts := IteratorResizeCallback.lexAll first | throwError "unsupported callback declaration"
  let some outer := Staged.header ts | throwError "unsupported callback header"
  let mut parts := #[(first,Item.declaration)]
  for block in blocks do
    let raw := "for" ++ block
    let some (.loop c) := Staged.read outer raw | throwError "unsupported callback loop {parts.size}"
    parts := parts.push (raw,Item.loop c)
  let some p := assemble (parts.toList.map Prod.snd) | throwError "expected callback loops"
  let binding := toExpr outer
  let ty := mkConst ``Item
  let reader := mkApp (mkConst ``Staged.read) binding
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Program) program
  let parse ← prove (mkApp (mkConst ``assemble) items) target
  let mut tail := toExpr ([] : List IteratorResizeCallback.Case)
  let mut all := mkConst ``Staged.empty
  for c in p.cases.reverse do
    let loop := toExpr c
    let ok ← prove (mkApp (mkConst ``Case.check) loop) (toExpr true)
    all := mkApp4 (mkConst ``Staged.cons) loop tail ok all
    tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``IteratorResizeCallback.Case) loop tail
  let ran := mkApp3 (mkConst ``Staged.checked) program (← mkEqRefl (toExpr true)) all
  return mkApp6 (mkConst ``Staged.Certificate.mk) (toExpr source) binding root program parse ran

open Lean Meta IteratorAttempt IteratorAttempt.Staged IteratorReplayFragments in
elab "iteratorAttemptSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut layout : Option Layout := none
  let mut pending : List String := []
  let mut parts : Array (String × Item) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    unless line.trimAsciiEnd.endsWith ";" do continue
    let text := String.intercalate "\n" pending.reverse
    let item ← match layout with
      | none => do
        let .ok ts := IteratorAttempt.lexAll text | pure none
        let some (s,[]) := IteratorAttempt.Read.setup ts | pure none
        pure (some (Item.setup s))
      | some l => pure (Staged.read l text)
    let some found := item | continue
    match found with
    | .endCall => continue
    | .setup s => layout := some s.layout
    | _ => pure ()
    parts := parts.push (text,found)
    pending := []
  let some l := layout | throwError "unsupported iteratorAttempt setup"
  let last := String.intercalate "\n" pending.reverse
  let some .endCall := Staged.read l last | throwError "incomplete callback after {parts.size} slices"
  parts := parts.push (last,Item.endCall)
  let some p := assemble (parts.toList.map Prod.snd) | throwError "unsupported callback pair"
  let binding := toExpr l
  let ty := mkConst ``Item
  let reader := mkApp (mkConst ``Staged.read) binding
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Program) program
  let parse ← prove (mkApp (mkConst ``assemble) items) target
  let ready ← prove (mkApp (mkConst ``Program.ready) program) (toExpr true)
  let mut ran := mkApp2 (mkConst ``IteratorAttempt.checked) program ready
  for a in [false,true] do
    for b in [false,true] do
      let valid := mkApp3 (mkConst ``Program.exact) program (toExpr a) (toExpr b)
      ran := mkApp ran (← prove valid (toExpr true))
  return mkApp6 (mkConst ``Staged.Certificate.mk) (toExpr source) binding root program parse ran

open Lean Meta IteratorStable IteratorStable.Staged IteratorReplayFragments in
elab "iteratorStableSnapshot%" label:str filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mode ← match label.getString with
    | "plain" => pure false
    | "array" => pure true
    | _ => throwError "unknown iteratorStable mode"
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := IteratorStable.read raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := IteratorStable.read last |
    throwError "incomplete iteratorStable command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported iteratorStable layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``IteratorStable.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``IteratorStable.Script) program
  let parse ← prove (mkApp (mkConst ``Staged.grouped) items) target
  let init ← prove (mkApp (mkConst ``Staged.ready) program) (toExpr true)
  let ctx := toExpr (IteratorStable.context mode p)
  let mut state := mkApp (mkConst ``IteratorStable.empty) (toExpr p.setup.initial)
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for action in p.actions do
    let token := toExpr action
    let (next,valid) ← match action with
      | .mutate m => do
        let valid ← prove (mkApp3 (mkConst ``Staged.step) ctx state token) (toExpr true)
        pure (mkApp2 (mkConst ``Mutation.apply) state (toExpr m),valid)
      | .observe q => do
        let query := toExpr q
        let fn ← prove (mkApp2 (mkConst ``Query.scoped) query ctx) (toExpr true)
        let test := mkApp2 (mkConst ``Query.accept) ctx state
        let num ← prove (mkApp2 test (toExpr false) query) (toExpr true)
        let big ← prove (mkApp2 test (toExpr true) query) (toExpr true)
        pure (state,mkApp6 (mkConst ``Staged.observe) ctx state query fn num big)
    steps := steps.push (state,next,token,valid)
    state := next
  let mut complete := mkApp2 (mkConst ``Staged.stop) ctx state
  let mut tail := toExpr ([] : List (IteratorStable.Action Query))
  let actionTy := mkApp (mkConst ``IteratorStable.Action) (mkConst ``IteratorStable.Query)
  for (s,t,a,ok) in steps.reverse do
    complete := mkAppN (mkConst ``Staged.more) #[ctx,s,t,a,tail,ok,← mkEqRefl t,complete]
    tail := mkApp3 (mkConst ``List.cons [.zero]) actionTy a tail
  let ran := mkApp4 (mkConst ``Staged.checked) (toExpr mode) program init complete
  return mkApp6 (mkConst ``Staged.Certificate.mk) (toExpr mode) (toExpr source) root program parse ran

open Lean Meta IteratorLocate IteratorLocate.Staged IteratorReplayFragments in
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
  let root ← tree source ty reader parts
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

open Lean Meta IteratorReplayFragments in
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

elab "iteratorFloatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IteratorFloat.lexAll body | throwError "unsupported iteratorFloat token"
  let some p := IteratorFloat.parse ts | throwError "unsupported iteratorFloat script"
  return Lean.toExpr (ts,p)

open Lean Meta IteratorReplayFragments in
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

open Lean Meta IteratorReplayFragments in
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

open Lean Meta IteratorSavedSlice IteratorSavedSlice.Staged IteratorReplayFragments in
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

open Lean Meta IteratorResizeEdit IteratorResizeEdit.Staged IteratorReplayFragments in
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

open Lean Meta IteratorReplayFragments in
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

open Lean Meta TypedRABAttempt TypedRABAttempt.Staged IteratorReplayFragments in
elab "typedRABAttemptSnapshot%" filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mut layout : Option Layout := none
  let mut pending : List String := []
  let mut parts : Array (String × Item) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    unless line.trimAsciiEnd.endsWith ";" do continue
    let text := String.intercalate "\n" pending.reverse
    let item ← match layout with
      | none => do
        let .ok ts := TypedRABAttempt.lexAll text | pure none
        let some (s,[]) := TypedRABAttempt.Read.setup ts | pure none
        pure (some (Item.setup s))
      | some l => pure (Staged.read l text)
    let some found := item | continue
    match found with
    | .endCall => continue
    | .setup s => layout := some s.layout
    | _ => pure ()
    parts := parts.push (text,found)
    pending := []
  let some l := layout | throwError "unsupported typedRABAttempt setup"
  let last := String.intercalate "\n" pending.reverse
  let some .endCall := Staged.read l last | throwError "incomplete callback after {parts.size} slices"
  parts := parts.push (last,Item.endCall)
  let some p := assemble (parts.toList.map Prod.snd) | throwError "unsupported callback pair"
  let binding := toExpr l
  let ty := mkConst ``Item
  let reader := mkApp (mkConst ``Staged.read) binding
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Program) program
  let parse ← prove (mkApp (mkConst ``assemble) items) target
  let ready ← prove (mkApp (mkConst ``Program.ready) program) (toExpr true)
  let mut ran := mkApp2 (mkConst ``TypedRABAttempt.combined) program ready
  for a in [false,true] do
    for b in [false,true] do
      let valid := mkApp3 (mkConst ``Program.exact) program (toExpr a) (toExpr b)
      ran := mkApp ran (← prove valid (toExpr true))
  return mkApp6 (mkConst ``Staged.Certificate.mk) (toExpr source) binding root program parse ran

open Lean Meta TypedRABStable TypedRABStable.Staged IteratorReplayFragments in
elab "typedRABStableSnapshot%" label:str filename:str : term => do
  let source ← IO.FS.readFile filename.getString
  let mode ← match label.getString with
    | "plain" => pure false
    | "array" => pure true
    | _ => throwError "unknown typedRABStable mode"
  let mut pending : List String := []
  let mut parts : Array (String × Piece) := #[]
  for line in source.splitOn "\n" do
    pending := line :: pending
    let edge := line.trimAsciiEnd
    unless edge.endsWith ";" || edge.endsWith "}" do continue
    let raw := String.intercalate "\n" pending.reverse
    let some item := TypedRABStable.read raw | continue
    if let .close := item then continue
    parts := parts.push (raw,item)
    pending := []
  let last := String.intercalate "\n" pending.reverse
  let some .close := TypedRABStable.read last |
    throwError "incomplete typedRABStable command after {parts.size} slices"
  parts := parts.push (last,.close)
  let some p := grouped (parts.toList.map Prod.snd) | throwError "unsupported typedRABStable layout"
  let ty := mkConst ``Piece
  let reader := mkConst ``TypedRABStable.read
  let root ← tree source ty reader parts
  let items := mkApp5 (mkConst ``IteratorFragments.Chunk.items) ty reader
    (toExpr true) (toExpr source) root
  let program := toExpr p
  let target := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``TypedRABStable.Script) program
  let parse ← prove (mkApp (mkConst ``Staged.grouped) items) target
  let init ← prove (mkApp (mkConst ``Staged.ready) program) (toExpr true)
  let ctx := toExpr (TypedRABStable.context mode p)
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
        let fn ← prove (mkApp2 (mkConst ``Query.scoped) query ctx) (toExpr true)
        let test := mkApp2 (mkConst ``Query.accept) ctx state
        let num ← prove (mkApp2 test (toExpr false) query) (toExpr true)
        let big ← prove (mkApp2 test (toExpr true) query) (toExpr true)
        pure (state,mkApp6 (mkConst ``Staged.observe) ctx state query fn num big)
    steps := steps.push (state,next,token,valid)
    state := next
  let mut complete := mkApp2 (mkConst ``Staged.stop) ctx state
  let mut tail := toExpr ([] : List (IteratorStable.Action Query))
  let actionTy := mkApp (mkConst ``IteratorStable.Action) (mkConst ``TypedRABStable.Query)
  for (s,t,a,ok) in steps.reverse do
    complete := mkAppN (mkConst ``Staged.more) #[ctx,s,t,a,tail,ok,← mkEqRefl t,complete]
    tail := mkApp3 (mkConst ``List.cons [.zero]) actionTy a tail
  let ran := mkApp4 (mkConst ``Staged.checked) (toExpr mode) program init complete
  return mkApp6 (mkConst ``Staged.Certificate.mk) (toExpr mode) (toExpr source) root program parse ran

open Lean Meta TypedRABLocate TypedRABLocate.Staged IteratorReplayFragments in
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

open Lean Meta TypedRABViews TypedRABViews.Staged IteratorReplayFragments in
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

open Lean Meta TypedRABResult TypedRABResult.Staged IteratorReplayFragments in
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

open Lean Meta IteratorReplayFragments in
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

open Lean Meta TypedRABWindow TypedRABWindow.Staged IteratorReplayFragments in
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

elab "typedRABLengthSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABLength.lexAll body | throwError "unsupported typedRABLength token"
  let some p := TypedRABLength.parse ts | throwError "unsupported typedRABLength script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

open Lean Meta IteratorReplayFragments in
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

elab "typedRABFloatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABFloat.lexAll body | throwError "unsupported typedRABFloat token"
  let some p := TypedRABFloat.parse ts | throwError "unsupported typedRABFloat script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedRABBackwardSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABBackward.lexAll body | throwError "unsupported typedRABBackward token"
  let some p := TypedRABBackward.parse ts | throwError "unsupported typedRABBackward script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedRABRestoredSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABRestored.lexAll body | throwError "unsupported typedRABRestored token"
  let some p := TypedRABRestored.parse ts | throwError "unsupported typedRABRestored script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedRABPrototypeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABPrototype.lexAll body | throwError "unsupported typedRABPrototype token"
  let some p := TypedRABPrototype.parse ts | throwError "unsupported typedRABPrototype script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

elab "typedRABExhaustedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := TypedRABExhausted.lexAll body | throwError "unsupported typedRABExhausted token"
  let some p := TypedRABExhausted.parse ts | throwError "unsupported typedRABExhausted script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))
