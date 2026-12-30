import Test262RegExpUnitSamples
import Test262RegExpTemplateReplay
import Lean.Elab.Term
import Lean.Meta.Tactic.AuxLemma
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
namespace JsProof.Test262.RegExpUnitEscape.Replay
open Lean Meta
open RegExpTemplateSegments.Replay (Slice scanAll readPieces discharge cons)
open RegExpTemplateSegments (Segment)

structure Phase where
  index : Nat
  before : Lean.Expr
  block : Lean.Expr
  valid : Lean.Expr

def step (before : Lean.Expr) (k : Nat) (b : Lean.Expr) : MetaM Phase := do
  let base := mkApp3 (mkConst ``RegExpUnitEscape.Valid.mk) before (toExpr k) b
  let valid ← RegExpTemplateSegments.Replay.verified (← discharge base 2)
  return ⟨k,before,b,valid⟩

def errorLine (s : Slice) : Bool := match s.input.words with
  | .word "assert"::.dot::.word "throws"::_ => true
  | _ => false

structure Trace where
  blocks : Lean.Expr
  tail : Lean.Expr
  errors : Lean.Expr
  proof : Lean.Expr

def close (rev : List Phase) (k : Nat) (before : Lean.Expr) (tail : List Slice) :
    MetaM Trace := do
  let xs := tail.map Slice.input
  let some es := errorRows 128 (RegExpTemplateSegments.words xs)
    | throwError "invalid syntax-error observations"
  let ss := tail.foldr (fun x acc => cons ``Segment x.term acc) (toExpr ([] : List Segment))
  let errors := Lean.ShareCommon.shareCommon (toExpr es)
  let stop := mkApp4 (mkConst ``Segments.stop) ss errors (toExpr k) before
  let mut proof ← RegExpTemplateSegments.Replay.verified (← discharge stop 1)
  let mut bs := toExpr ([] : List Block)
  for p in rev do
    let more := mkAppN (mkConst ``Segments.more)
      #[ss,errors,p.before,toExpr p.index,p.block,bs,p.valid,proof]
    proof ← RegExpTemplateSegments.Replay.verified more
    bs := cons ``Block p.block bs
  return ⟨bs,ss,errors,proof⟩

def prepare (slices : List Slice) : MetaM Trace := do
  let mut current := RegExpRawUnits.initial
  let mut before := mkConst ``RegExpRawUnits.root
  let mut rev := []
  let mut k := 128
  for s in slices do
    if errorLine s then break
    let some qs := RegExpRawUnits.rows 128 s.input.words | throwError "unsupported observation"
    let some next := RegExpRawUnits.walk current qs | throwError "failed observation"
    unless qs.length < k do throwError "too many statements"
    k := k - qs.length
    let change := Lean.ShareCommon.shareCommon (toExpr (RegExpRawUnits.delta current next))
    let q := Lean.ShareCommon.shareCommon (toExpr qs)
    let b := mkApp3 (mkConst ``Block.mk) s.term q change
    rev := (← step before k b)::rev
    before := Lean.ShareCommon.shareCommon (toExpr (RegExpRawUnits.delta RegExpRawUnits.initial next))
    current := next
  close rev k before (slices.drop rev.length)

elab "regExpUnitSegments%" stem:str raw:ident hdr:ident body:ident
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
    #[raw,hdr,body,plan.blocks,plan.tail,plan.errors,binding,comment,spelling,coverage,plan.proof]
  discharge base 2

end JsProof.Test262.RegExpUnitEscape.Replay
