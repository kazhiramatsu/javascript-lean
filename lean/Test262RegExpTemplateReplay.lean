import Test262RegExpTemplateCovered
import Test262ReplayFragments
import Lean.Elab.Term
import Lean.Meta.Tactic.AuxLemma
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
namespace JsProof.Test262.RegExpTemplateSegments.Replay
open Lean Meta

/-- The suggested cuts have no semantic force. A missing newline, open
comment, unterminated statement or wrong scanner offset must still fail. -/
def pieces (s : String) : List String := Id.run do
  let mut first := true
  let mut pending := ""
  let mut out := #[]
  let mut prior := false
  for line in s.splitOn "\n" do
    let errorLine := line.trimAsciiStart.startsWith "assert.throws"
    if errorLine && !prior && !pending.isEmpty then
      out := out.push pending
      pending := ""
    prior := prior || errorLine
    pending := pending ++ (if first then "" else "\n") ++ line
    first := false
    if line.trimAsciiEnd.endsWith ";" || line.trimAsciiStart.startsWith "//" then
      out := out.push pending
      pending := ""
  if !pending.isEmpty || out.isEmpty then out := out.push pending
  return out.toList

def verified (prf : Lean.Expr) : MetaM Lean.Expr := do
  return mkConst (← mkAuxLemma [] (← inferType prf) prf)

def discharge (initial : Lean.Expr) (n : Nat) : MetaM Lean.Expr := do
  let mut e := initial
  for _ in [:n] do
    let .forallE _ dom _ _ ← whnf (← inferType e) | throwError "missing premise"
    let some (_,_,rhs) := dom.eq? | throwError "missing equation"
    let valid := mkConst (← mkAuxLemma [] dom (← mkEqRefl rhs))
    e := mkApp e valid
  return e

def readPieces (stem : String) : IO (List String) := do
  let fragments := pieces (← IO.FS.readFile (stem ++ ".body"))
  let header ← IO.FS.readFile (stem ++ ".header")
  let raw ← IO.FS.readFile (stem ++ ".raw")
  if header ++ RegExpNameParts.join fragments != raw then
    throw <| IO.userError "source disagrees with header and segment text"
  return fragments

elab "regExpFragmentList%" stem:str : term => do
  return toExpr (← readPieces stem.getString)

structure Subtree where
  frag : List String
  txt : String
  proof : Lean.Expr

def paired (a b : Subtree) : MetaM Subtree := do
  let c := a.txt ++ b.txt
  let base := mkAppN (mkConst ``RegExpNameParts.Spells.pair)
    #[toExpr a.frag,toExpr a.txt,toExpr b.frag,toExpr b.txt,toExpr c,a.proof,b.proof]
  let linked ← ReplayFragments.joinText a.txt b.txt
  let joined ← verified (mkApp base linked)
  return ⟨a.frag ++ b.frag,c,joined⟩

def nextLayer (forest : List Subtree) : MetaM (List Subtree) := do
  let mut res := []
  let mut left := none
  for t in forest do
    match left with
    | none => left := some t
    | some p =>
      res := (← paired p t)::res
      left := none
  if let some a := left then res := a::res
  return res.reverse

def spelling (fragments : List String) : MetaM Lean.Expr := do
  let mut forest := fragments.map fun s =>
    Subtree.mk [s] s (mkApp (mkConst ``RegExpNameParts.Spells.single) (toExpr s))
  while forest.length > 1 do forest ← nextLayer forest
  let [result] := forest | throwError "empty source"
  return result.proof

elab "regExpFragmentLink%" stem:str : term => do
  spelling (← readPieces stem.getString)

elab "regExpFragmentBind%" stem:str : term => do
  let header ← IO.FS.readFile (stem.getString ++ ".header")
  let body ← IO.FS.readFile (stem.getString ++ ".body")
  mkEqSymm (← ReplayFragments.joinText header body)

def cons (name : Name) (x xs : Lean.Expr) :=
  mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst name) x xs

structure Slice where
  input : Segment
  term : Lean.Expr
  seen : Lean.Expr

def assemble (initial : Bool) (p : Segment) : MetaM Slice := do
  let t := Lean.ShareCommon.shareCommon (toExpr p)
  let base := mkApp3 (mkConst ``Seen.mk) (toExpr initial) (toExpr p.pos) t
  let ok ← verified (← discharge base 3)
  return ⟨p,t,ok⟩

def scanAll (ss : List String) : MetaM (List Slice × Lean.Expr) := do
  let mut offset : Nat := 0
  let mut rev := []
  for s in ss do
    let width := s.utf8ByteSize
    let some ws := projected (offset == 0) offset width s | throwError "invalid lexical boundary"
    let p ← assemble (offset == 0) ⟨s,offset,width,ws⟩
    rev := p::rev
    offset := offset + width
  let mut proof := mkApp2 (mkConst ``All.nil) (toExpr false) (toExpr offset)
  let mut rest := toExpr ([] : List Segment)
  for p in rev do
    let step := mkAppN (mkConst ``All.next)
      #[toExpr (p.input.pos == 0),toExpr p.input.pos,p.term,rest,p.seen,proof]
    proof ← verified step
    rest := cons ``Segment p.term rest
  return (rev.reverse,proof)

end JsProof.Test262.RegExpTemplateSegments.Replay
