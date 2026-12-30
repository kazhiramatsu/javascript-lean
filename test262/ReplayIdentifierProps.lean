import ReplayBasis
import Test262IdentifierProps
import Test262IdentifierPropsParts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values
open JsProof.Test262.IdentifierProps (Program)
open JsProof.Test262.IdentifierProps.Parts (Source Segment pack output join)

def identifierPropsSource (s : Source false) (p : Program) := (s,p)

def identifierPropsTicks (b : Bool) (source : String) : Option Segment := do
  let mut chars := JsProof.bytes source
  let mut line := b
  let mut n := 0
  for _ in [:chars.length] do
    let c::rest := chars | break
    let (part,tail) ← IdentifierProps.step line c rest
    line := part.after
    chars := tail
    n := n+1
  guard chars.isEmpty
  let some (ts,endLine,[]) := IdentifierProps.Parts.slice n b (JsProof.bytes source) | none
  return ⟨source,n,ts,endLine⟩

open Lean Meta in
elab "identifierProps%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IdentifierProps.lex body | throwError "invalid property tokens"
  let some program := IdentifierProps.parse ts | throwError "invalid property test syntax"
  let prove := fun (lhs rhs : Expr) => do
    let ty ← mkEq lhs rhs
    let name ← mkAuxLemma [] ty (← mkEqRefl rhs)
    pure (mkConst name)
  let lines := (body.splitOn "\n").toArray
  let mut blocks : Array String := #[]
  for i in [:lines.size:14] do
    blocks := blocks.push (String.intercalate "\n" (lines.extract i (i+14)).toList)
  let mut tree := none
  for i in (List.range blocks.size).reverse do
    let text := blocks[i]!
    let line := i != 0
    let start := toExpr line
    let fragment ← match tree with
      | none => do
        let some last := IdentifierProps.Parts.pack line text | throwError "invalid final segment"
        let src := toExpr text
        let tokens := toExpr last
        let lhs := mkApp2 (mkConst ``IdentifierProps.Parts.pack) start src
        let rhs := mkApp (mkConst ``IdentifierProps.Parts.output) tokens
        let ok ← prove lhs rhs
        pure (mkApp4 (mkConst ``IdentifierProps.Parts.last) start src tokens ok)
      | some suffix => do
        let some part := identifierPropsTicks line text | throwError "invalid segment {i}"
        let a := toExpr part
        let lhs := mkApp2 (mkConst ``Segment.pre) start a
        let rhs := mkApp (mkConst ``Segment.post) a
        let ok ← prove lhs rhs
        pure (mkApp4 (mkConst ``IdentifierProps.Parts.join) start a ok suffix)
    tree := some fragment
  let some actual := tree | throwError "empty property source"
  return mkApp2 (mkConst ``identifierPropsSource) actual (toExpr program)
