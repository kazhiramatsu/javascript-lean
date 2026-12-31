import ReplayBasis
import Test262DateDefaultRows

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
open JsProof.Test262

structure DateDefaultRowsSnapshot where
  a : String
  b : String
  c : String
  d : String
  i : Nat
  j : Nat
  k : Nat
  n : Nat
  x : Option Lex.Tokens
  y : Option Lex.Tokens
  z : Option Lex.Tokens
  w : Option Lex.Tokens
  tokens : Lex.Tokens
  program : DateDefaultRows.Program
  deriving Lean.ToExpr

elab "dateDefaultRowsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok tokens := DateDefaultRows.lexAll body | throwError "unsupported two-realm Date default conversion script tokens"
  let some invocation := DateDefaultRows.parse tokens | throwError "unsupported two-realm Date default conversion script"
  let ((a,b),(c,d)) := DateDefaultRows.chunks body
  let i := a.utf8ByteSize
  let j := b.utf8ByteSize
  let k := c.utf8ByteSize
  let n := d.utf8ByteSize
  let proposal : DateDefaultRowsSnapshot := ⟨a,b,c,d,i,j,k,n,
    StringLiteralScan.initial i a,StringLiteralScan.continuation i j b,
    StringLiteralScan.continuation (i+j) k c,StringLiteralScan.continuation (i+j+k) n d,
    tokens,invocation⟩
  return Lean.ShareCommon.shareCommon (Lean.toExpr proposal)
