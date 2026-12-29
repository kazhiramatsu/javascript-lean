import Test262Uint8DecodeRun
import Test262Uint8HexCases

/-!
Read every assertion operand, including both the subarray and backing-array checks. Abrupt snapshots retain the actual prefix instead of assigning the expected view to the destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Decode
open JsProof.Values JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Test262.Runtime (Lexeme Tokens)
open Uint8Store.Read
open Uint8Encode (Options)
open Uint8Encode.Read (trailing)
namespace Read

def fromCall : Parts := [.word "Uint8Array",.dot,.word "fromBase64",.lp]
def setCall (name : String) : Parts := [.word name,.dot,.word "setFromBase64",.lp]

def input : Parser (Text × Options) := fun ts => do
  let (s,t) ← text ts
  let (opts,t) ← trailing t
  return ((s,opts),← take [.rp] t)

def factoryCase : Parser (Probe Request) := fun ts => do
  let ((s,opts),t) ← input (← take (Uint8Store.Read.compare ++ fromCall) ts)
  let (expected,t) ← vector (← take [.comma] t)
  return (⟨⟨none,s,opts,[]⟩,.fresh expected⟩,← take [.rp,.semi] t)

def reject : Parser (Probe Request) := fun ts => do
  let t ← take throwsSyntax ts
  let (dst,t) ← match t with
    | ⟨.word "var",_⟩::_ => do
      let (data,t) ← newTarget "target" t
      pure (some (Target.full data),← take (setCall "target") t)
    | _ => do pure (none,← take fromCall t)
  let ((s,opts),t) ← input t
  return (⟨⟨dst,s,opts,[]⟩,.thrown none⟩,← take close (← endStmt t))

def setRead (name : String) : Parser (Text × Options × Report) := fun ts => do
  let ((s,opts),t) ← input (← take (Uint8Store.Read.bind "result" ++ setCall name) ts)
  let (r,t) ← counts (← take [.semi] t)
  return ((s,opts,r),t)

def destination : Parser (Probe Request) := fun ts => do
  let (data,t) ← newTarget "target" ts
  let ((s,opts,r),t) ← setRead "target" t
  let (v,t) ← expected "target" t
  return (⟨⟨some (.full data),s,opts,[]⟩,.result r v none⟩,t)

def subarray : Parser (Probe Request) := fun ts => do
  let (data,t) ← newTarget "base" ts
  let (a,t) ← number (← take (Uint8Store.Read.bind "subarray" ++
    [.word "base",.dot,.word "subarray",.lp]) t)
  let (z,t) ← number (← take [.comma] t)
  guard (a ≤ z && z ≤ data.length)
  let ((s,opts,r),t) ← setRead "subarray" (← take [.rp,.semi] t)
  let (v,t) ← expected "subarray" t
  let (bytes,t) ← expected "base" t
  let target := Uint8Hex.Read.sectionView data a z
  return (⟨⟨some target,s,opts,[]⟩,.result r v (some bytes)⟩,t)

/-- First initialize a top-level var. Only then is bare reassignment admissible.
Extra string literals serve solely as assertion messages. -/
def snapshot (first : Bool) : Parser (Probe Request) := fun ts => do
  let init := if first then Uint8Store.Read.bind "target" else [.word "target",.eq]
  let (data,t) ← vector (← take (init ++ allocate) ts)
  let ((s,opts),t) ← input (← take ([.rp,.semi] ++ throwsSyntax ++ setCall "target") t)
  let (_,t) ← text (← take [.semi,.rc,.comma] t)
  let (out,t) ← vector (← take ([.rp,.semi] ++ Uint8Store.Read.compare ++
    [.word "target",.comma]) t)
  let (_,t) ← text (← take [.comma] t)
  return (⟨⟨some (.full data),s,opts,[]⟩,.thrown (some out)⟩,← take [.rp,.semi] t)

def snapshots : Nat → Bool → Tokens → Option Program
  | 0,_,_ => none
  | _+1,false,[] => some []
  | n+1,first,ts => do
    let (step,t) ← snapshot first ts
    return step :: (← snapshots n false t)

end Read

end JsProof.Test262.Uint8Decode
