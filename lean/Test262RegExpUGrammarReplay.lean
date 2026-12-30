import Test262RegExpUGrammarObserved
import Test262RegExpUGrammarSamples
import Test262RegExpTemplateReplay
import Lean.Elab.Term
import Lean.Meta.Tactic.AuxLemma
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
namespace JsProof.Test262.RegExpUGrammar.Replay
open Lean Meta
open RegExpTemplateSegments.Replay (Slice scanAll readPieces discharge cons)

structure Phase where
  index : Nat
  before : Lean.Expr
  block : Lean.Expr
  valid : Lean.Expr

def snapshot (r : StringFlags.Realm) : Lean.Expr :=
  Lean.ShareCommon.shareCommon (toExpr (RegExpRawUnits.delta RegExpRawUnits.initial r))

def step (before : Lean.Expr) (k : Nat) (b : Lean.Expr) (start : StringFlags.Realm)
    (qs : Program) (after : Lean.Expr) : MetaM Phase := do
  let base := mkApp3 (mkConst ``RegExpUGrammar.Valid.mk) before (toExpr k) b
  let head ← discharge base 1
  let execution ← match qs with
    | [.observed q] => do
      let some (a,t) := matched start q | throwError "invalid exec result"
      let operation := mkAppN (mkConst ``RegExpUGrammar.observed)
        #[before,Lean.ShareCommon.shareCommon (toExpr q),after,toExpr a,snapshot t]
      let completed ← RegExpTemplateSegments.Replay.verified (← discharge operation 3)
      pure (mkApp head completed)
    | _ => discharge head 1
  let valid ← RegExpTemplateSegments.Replay.verified execution
  return ⟨k,before,b,valid⟩

structure Trace where
  blocks : Lean.Expr
  proof : Lean.Expr

def close (rev : List Phase) (k : Nat) (before : Lean.Expr) : MetaM Trace := do
  let mut proof := mkApp2 (mkConst ``Segments.stop) (toExpr k) before
  let mut bs := toExpr ([] : List Block)
  for p in rev do
    let more := mkAppN (mkConst ``Segments.more) #[p.before,toExpr p.index,p.block,bs,p.valid,proof]
    proof ← RegExpTemplateSegments.Replay.verified more
    bs := cons ``Block p.block bs
  return ⟨bs,proof⟩

def prepare (slices : List Slice) : MetaM Trace := do
  let mut current := RegExpRawUnits.initial
  let mut before := mkConst ``RegExpRawUnits.root
  let mut rev := []
  let mut k := 128
  for s in slices do
    let some qs := rows 128 s.input.words | throwError "unsupported observation"
    let some next := walk current qs | throwError "failed observation"
    unless qs.length ≤ k do throwError "too many statements"
    k := k - qs.length
    let change := Lean.ShareCommon.shareCommon (toExpr (RegExpRawUnits.delta current next))
    let q := Lean.ShareCommon.shareCommon (toExpr qs)
    let b := mkApp3 (mkConst ``Block.mk) s.term q change
    let after := snapshot next
    rev := (← step before k b current qs after)::rev
    before := after
    current := next
  close rev k before

elab "regExpGrammarSegments%" stem:str raw:ident hdr:ident body:ident
    binding:ident comment:ident spelling:ident : term => do
  let raw ← Elab.Term.elabTerm raw none
  let hdr ← Elab.Term.elabTerm hdr none
  let body ← Elab.Term.elabTerm body none
  let binding ← Elab.Term.elabTerm binding none
  let comment ← Elab.Term.elabTerm comment none
  let spelling ← Elab.Term.elabTerm spelling none
  let (slices,coverage) ← scanAll (← readPieces stem.getString)
  let plan ← prepare slices
  let base := mkAppN (mkConst ``pass_segments)
    #[raw,hdr,body,plan.blocks,binding,comment,spelling,coverage,plan.proof]
  discharge base 1

end JsProof.Test262.RegExpUGrammar.Replay
