import Test262ArgumentIsolationAssembly
import Test262RegExpTemplateReplay
import Lean.Elab.Term

/-! Each proposed declaration cut is independent of the following source.
The prefix, the final exact byte spelling and the generated eval input
trace are all checked by the kernel. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
namespace JsProof.Test262.ArgumentIsolation.Replay
open Lean Meta
open Lean.Elab.Term (TermElabM)
open RegExpTemplateSegments.Replay (cons spelling)

def fragments (body : String) : List String := Id.run do
  let mut parts := []
  let mut current := ""
  let mut upper := false
  let mut first := true
  for line in body.splitOn "\n" do
    if !first then current := current ++ "\n"
    if line.startsWith "var upper;" || (line.startsWith "function " && !upper) then
      parts := current :: parts
      current := ""
    if line.startsWith "var upper;" then upper := true
    if line.startsWith "function " then upper := false
    current := current ++ line
    first := false
  return (current :: parts).reverse

def snapshot (initial : Bool) (text : String) : MetaM SmScanner.Piece := do
  let raw := bytes text
  let mut input := raw
  let mut ticks := 0
  let mut line := initial
  while !input.isEmpty do
    let c::cs := input | throwError "missing scanner input"
    let some (q,tail) := piece line c cs | throwError "unsupported argument isolation token"
    input := tail
    line := q.after
    ticks := ticks + 1
  let some (tokens,out,[]) := SmScanner.block scheme ticks initial raw
    | throwError "incomplete argument isolation scan"
  return ⟨text,ticks,out,tokens,false⟩

def prove (start : Lean.Expr) (count : Nat) : MetaM Lean.Expr := do
  let mut e := start
  for _ in [:count] do
    let .forallE _ domain _ _ ← whnf (← inferType e) | throwError "missing equation parameter"
    let some (_,_,rhs) := (← whnf domain).eq? | throwError "missing equation"
    let witness := mkConst (← mkAuxLemma [] domain (← mkEqRefl rhs))
    e := mkApp e witness
  RegExpTemplateSegments.Replay.verified e

structure Proof where
  slices : Lean.Expr
  programs : Lean.Expr
  results : Lean.Expr
  sections : Lean.Expr

def checked (pieces : List String) : MetaM Proof := do
  let mut prev := none
  for src in pieces.reverse do
    let input ← snapshot true src
    let some (decl,[]) := definition input.tokens | throwError "unsupported argument declaration"
    let some summary := summarize decl | throwError "failed arguments assertion in {decl.name}"
    let p := ShareCommon.shareCommon (toExpr input)
    let d := ShareCommon.shareCommon (toExpr decl)
    let s := ShareCommon.shareCommon (toExpr summary)
    let group ← prove (mkApp3 (mkConst ``Group.mk) p d s) 2
    let part ← match prev with
    | none => do
      let endPart ← prove (mkApp (mkConst ``EndPart.mk) p) 3
      let pr ← RegExpTemplateSegments.Replay.verified (mkAppN (mkConst ``Sections.last) #[p,d,s,endPart,group])
      pure (Proof.mk (toExpr [input]) (toExpr [decl]) (toExpr [summary]) pr)
    | some (tail : Proof) => do
      let cut ← prove (mkApp2 (mkConst ``OpenPart.mk) (toExpr true) p) 4
      let pr ← RegExpTemplateSegments.Replay.verified (mkAppN (mkConst ``Sections.more)
        #[p,d,s,tail.slices,tail.programs,tail.results,cut,group,tail.sections])
      pure (Proof.mk (cons ``SmScanner.Piece p tail.slices)
        (cons ``Definition d tail.programs) (cons ``Summary s tail.results) pr)
    prev := some part
  let some plan := prev | throwError "missing argument declarations"
  return plan

def certificate (stem : String) (raw header body log binding comment : Lean.Expr) : TermElabM Lean.Expr := do
  let src ← IO.FS.readFile (stem ++ ".body")
  let first::parts := fragments src | throwError "empty source"
  let p := ShareCommon.shareCommon (toExpr (← snapshot false first))
  let cut ← prove (mkApp2 (mkConst ``OpenPart.mk) (toExpr false) p) 4
  let intro ← prove (mkApp2 (mkConst ``Introduction.mk) p cut) 1
  let all ← checked parts
  let text ← spelling (first::parts)
  let start := mkAppN (mkConst ``certify)
    #[raw,header,body,p,all.slices,all.programs,all.results,log,
      binding,comment,text,intro,all.sections]
  prove start 2

end JsProof.Test262.ArgumentIsolation.Replay
