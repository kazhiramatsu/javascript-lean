import Test262RegExpGroupOrderRun

/-! The first comparison adds objects but does not mutate any
primordial or observable auxiliary state. Enforce this on the exact
heap through a kernel equality at the statement boundary. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpGroupOrder
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpResultProbe (Monitor initial monitor monitored Monitored root rooted Root)

open RegExpIterator (globalId)

open RegExpGroupView (expectedKeys checkArray factory)
open RegExpResultProbe (namesPath)

/-- Reify the answer and new allocations from the first RegExp.
The left literal, if any, must already have been allocated. -/
structure MatchImage where
  value : Objects.Value
  suffix : List Object
  deriving Lean.ToExpr

def input (f : First) : World :=
  match f.binding with
  | some _ => initial
  | none => ((RegExpReferences.left initial (.literal (expectedKeys f.expected))).getD
      (0,initial)).2

def matched (f : First) := evaluate f.source.expr (input f)

def proposal (f : First) : Option MatchImage := do
  let (v,h) ← matched f
  return ⟨v,h.nodes.drop initial.nodes.length⟩

def recover (r : MatchImage) : Objects.Value × World :=
  (r.value,{initial with nodes := initial.nodes ++ r.suffix})

def collect (f : First) (r : MatchImage) : Option (ObjectId × World) := do
  guard (RegExpMatch.resolve (input f) namesPath)
  let (.object i,u) := recover r | none
  let j ← root f.source.indexed i u
  let g ← RegExpShadow.ref j u
  let o ← u.node g
  Enumerate.create factory u (o.ownKeys.filterMap Enumerate.onlyNames)

theorem collect_eq (hit : matched f = some (recover r)) :
    names f.source (input f) = collect f r := by
  unfold matched at hit
  unfold names collect
  rw [hit]
  rfl

def inspected (f : First) (r : MatchImage) (e : Env) : Option (Env × World) := do
  match f.binding with
  | some name =>
    let (i,u) ← collect f r
    let next ← e.initialize (key name) (.object i)
    return (next,← checkArray u i (expectedKeys f.expected))
  | none =>
    let next : Option World := do
      let (i,_) ← RegExpReferences.left initial (.literal (expectedKeys f.expected))
      let (j,t) ← collect f r
      guard (RegExpReferences.agrees t j i)
      return t
    return (e,← next)

theorem inspected_eq (hit : matched f = some (recover r)) :
    beginWith e initial f = inspected f r e := by
  have eq := collect_eq hit
  obtain ⟨b,s,ks⟩ := f
  cases b with
  | some name =>
    change names s initial = _ at eq
    rw [beginWith,eq];rfl
  | none =>
    unfold input at eq
    cases made : RegExpReferences.left initial (.literal (expectedKeys ks)) with
    | none =>
      unfold beginWith compareDirect inspected
      dsimp only
      rw [made];rfl
    | some pair =>
      obtain ⟨i,u⟩ := pair
      dsimp only at eq
      rw [made] at eq
      change names s u = _ at eq
      unfold beginWith compareDirect inspected
      dsimp only
      rw [made]
      dsimp only [Bind.bind,Option.bind]
      rw [eq]

def afterMatch (p : Program) (r : MatchImage) : Option (Env × World) := do
  let e ← RegExpTrack.start initial false p.bindings
  inspected p.first r e

theorem setup_eq (hit : matched p.first = some (recover r)) :
    setup p = afterMatch p r := by
  unfold setup afterMatch
  cases cell : RegExpTrack.start initial false p.bindings with
  | none => rfl
  | some e => exact inspected_eq hit

structure Checkpoint where
  locals : TopLevel.Versions
  suffix : List Object
  deriving Lean.ToExpr

def candidate (p : Program) : Option Checkpoint := do
  let (a,h) ← setup p
  return ⟨a.locals,h.nodes.drop initial.nodes.length⟩

def resumeAt (_p : Program) (c : Checkpoint) : Env × World :=
  (⟨(initial.node globalId).getD {},c.locals⟩,{initial with nodes := initial.nodes ++ c.suffix})

theorem replay (p : Program) (c : Checkpoint)
    (first : setup p = some (resumeAt p c))
    (second : (finish p (resumeAt p c)).isSome = true) :
    check p = true := by
  rw [check,run,first]
  exact second

end JsProof.Test262.RegExpGroupOrder
