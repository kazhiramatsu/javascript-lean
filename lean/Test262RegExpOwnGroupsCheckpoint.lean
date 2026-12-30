import Test262RegExpOwnGroupsRun

/-! Reify the modified prototype, fresh suffix and lexical cells.
The kernel checks the full environment and heap equality. The proposed
checkpoint has no authority to skip a side effect or change a binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpOwnGroups
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpResultProbe (Monitor initial monitor monitored Monitored root rooted Root)

open RegExpResultProbe (untouched countFromZero)
open RegExpIterator (globalId)

def setup (p : Program) : Option (Env × World) := do
  let e ← RegExpTrack.start initial false p.names
  monitor p.before e initial

structure Checkpoint where
  locals : TopLevel.Versions
  target : Object
  suffix : List Object
  deriving Lean.ToExpr

def candidate (p : Program) : Option Checkpoint := do
  let (a,h) ← setup p
  let obj ← h.node p.before.site.owner
  return ⟨a.locals,obj,h.nodes.drop initial.nodes.length⟩

def resumeAt (p : Program) (c : Checkpoint) : Env × World :=
  let base := countFromZero p.before.counter initial
  let u := base.setNode p.before.site.owner c.target
  (⟨(initial.node globalId).getD {},c.locals⟩,{u with nodes := u.nodes ++ c.suffix})

def finish (p : Program) (s : Env × World) : Option World := do
  let (a,h) := s
  let (.object i,u) ← evaluate p.expr h | none
  let j ← root p.indexed i u
  let g ← RegExpShadow.ref j u
  let _ ← a.initialize (key p.name) (.object g)
  let t ← checkValue g (key p.field) u p.expected
  guard (noParent t g && untouched p.before.counter t)
  return t

theorem replay (p : Program) (c : Checkpoint)
    (first : setup p = some (resumeAt p c))
    (second : (finish p (resumeAt p c)).isSome = true) :
    check p = true := by
  have split : run p = (setup p).bind (finish p) := by
    unfold run setup
    cases q : RegExpTrack.start initial false p.names with
    | none => rfl
    | some e => rfl
  rw [check,split,first]
  exact second

end JsProof.Test262.RegExpOwnGroups
