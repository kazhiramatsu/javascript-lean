import ReplayBasis
import Test262IteratorRegrowStage
import Test262IteratorResize
import Test262IteratorResizeCallbackStage
import Test262IteratorAttemptStage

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
