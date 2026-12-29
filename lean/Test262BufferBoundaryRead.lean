import Test262BufferBoundaryReference

/-!
The declaration and the method base are separate tokens. The unresolved profile
requires the spelling ab at the call and sab at declaration and in typeof. No
implicit global alias is introduced. Every try/catch and assertion is consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBoundary
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Attempt


open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take finish ascii)

abbrev lex := BufferAttempt.lex

structure Init where
  length : Nat
  max : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | resize (b : Init) (arg : Option Nat) (expected : Nat)
  | unbound (b : Init) (arg : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.unresolved : Program → Bool
  | .unbound .. => true
  | _ => false

namespace Read

def init (x c : String) (ts : Tokens) : Option (Init × Tokens) := do
  let ⟨.number n,_⟩ :: r ← take [.word "var",.word x,.eq,.word "new",.word c,.lp] ts | none
  let ⟨.number m,_⟩ :: r ← take [.comma,.lc,.word "maxByteLength",.colon] r | none
  guard (n ≤ 65536 && m ≤ 65536)
  return (⟨n,m⟩,← take [.rc,.rp,.semi] r)

def attemptHead (x method : String) (ts : Tokens) : Option Tokens :=
  take [.word "var",.word "result",.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "typeof",.word x,.dot,.word method,.comma,.str (ascii "function"),.rp,.semi,
    .word "try",.lc,.word "result",.eq,.word "ab",.dot,.word method,.lp] ts

def caught (ts : Tokens) :=
  take [.rp,.semi,.rc,.word "catch",.lp,.word "_",.rp,.lc] ts

def last (ts : Tokens) : Option Unit := do
  let [] ← finish (← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",
    .comma,.word "undefined"] ts) | none
  return ()

def unbound (ts : Tokens) : Option Program := do
  let (b,r) ← init "sab" "SharedArrayBuffer" ts
  let ⟨.number n,_⟩ :: r ← attemptHead "sab" "grow" r | none
  let _ ← last (← take [.rc] (← caught r))
  return .unbound b n

def argument : Tokens → Option (Option Nat × Tokens)
  | ⟨.number n,_⟩ :: r => some (some n,r)
  | ts => some (none,ts)

def resize (ts : Tokens) : Option Program := do
  let (b,r) ← init "ab" "ArrayBuffer" ts
  let r ← take [.word "var",.word "caught",.eq,.word "false",.semi] r
  let (n,r) ← argument (← attemptHead "ab" "resize" r)
  let r ← take [.word "caught",.eq,.word "true",.semi,.rc,
    .word "try",.lc,.word "ab",.dot,.word "slice",.lp,.rp,.semi,.rc,
    .word "catch",.lp,.word "_",.rp,.lc,.word "throw"] (← caught r)
  let ⟨.word "new",false⟩ :: r := r | none
  let ⟨.str _,_⟩ :: r ← take [.word "Test262Error",.lp] r | none
  let ⟨.number v,_⟩ :: r ← take [.rp,.semi,.rc,.word "assert",.lp,.word "caught",.word "||",
    .word "ab",.dot,.word "byteLength",.same] r | none
  let _ ← last (← finish r)
  return .resize b n v

end Read

def parse (ts : Tokens) : Option Program := Read.resize ts <|> Read.unbound ts

end JsProof.Test262.BufferBoundary
