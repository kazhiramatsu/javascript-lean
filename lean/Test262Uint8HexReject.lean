import Test262Uint8HexCases

/-!
Every callback, literal array and final assertion is required. A subgrammar permits ASI only at the positions where the following token rules out continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Hex
open JsProof.Values JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Test262.Runtime (Lexeme Tokens)

open JsProof.Test262.Uint8Store.Read
namespace Read

def thrown (x : Request) := Probe.mk x (.thrown none)

def oddFactory : Parser (Probe Request) := fun ts => do
  let (s,t) ← text (← take (throwsSyntax ++ fromCall) ts)
  let t ← endStmt (← take [.rp] t)
  return (thrown (.fromHex s),← take close t)

def blank (name message : String) : Parser (Probe Request) := fun ts => do
  let (n,t) ← number (← take (Uint8Store.Read.bind name ++ allocate) ts)
  guard (n ≤ 4096)
  let (s,t) ← text (← take ([.rp,.semi] ++ throwsSyntax ++ setCall name) t)
  let t ← endStmt (← take [.rp] t)
  let t ← take [.rc,.comma,str message,.rp,.semi] t
  return (thrown (.setFromHex (.full (List.replicate n 0)) s),t)

def oddTargets : Parser Program := fun ts => do
  let (a,t) ← blank "zeroLength" "Uint8Array has length 0" ts
  let (b,t) ← blank "nonZeroLength" "Uint8Array has length >0" t
  return ([a,b],t)

def rejectFactory (xs : List Text) : Parser Program := fun ts => do
  let t ← take (throwsSyntax ++ fromCall ++ [.word "value",.rp]) ts
  let t ← take (close ++ close) (← endStmt t)
  return (xs.map (fun s => thrown (.fromHex s)),t)

def rejectInto (xs : List Text) : Parser Program := fun ts => do
  let (v,t) ← newTarget "target" (← take throwsSyntax ts)
  let t ← take (setCall "target" ++ [.word "value",.rp]) t
  let t ← take (close ++ close) (← endStmt t)
  return (xs.map (fun s => thrown (.setFromHex (.full v) s)),t)

def snapshot : Parser (List Nat) := fun ts => do
  vector (← take (Uint8Store.Read.compare ++ [.word "target",.comma]) ts)

def prefixFailure (xs : List Text) : Parser Program := fun ts => do
  let (v,t) ← newTarget "target" ts
  let t ← take (throwsSyntax ++ setCall "target" ++ [.word "value",.rp]) t
  let (image,t) ← snapshot (← take close (← endStmt t))
  let t ← take ([.comma,str "decoding from ",.plus,.word "value",.rp,.semi] ++ close) t
  let (last,t) ← newTarget "target" t
  let (s,t) ← text (← take (throwsSyntax ++ setCall "target") t)
  let (final,t) ← snapshot (← take close (← endStmt (← take [.rp] t)))
  let t ← take [.comma,str "when length is odd no data is written",.rp,.semi] t
  let test := fun b data x => Probe.mk (Request.setFromHex (.full b) x) (.thrown (some data))
  return (xs.map (test v image) ++ [test last final s],t)

def failures : Parser Program := fun ts => do
  let (xs,t) ← array text (← take (Uint8Store.Read.bind "illegal") ts)
  guard (!xs.isEmpty)
  let t ← take (loop "illegal" "value") t
  rejectFactory xs t <|> rejectInto xs t <|> prefixFailure xs t

end Read

def lex := BufferSlots.lex

def parse (ts : Tokens) : Option Program := do
  let _::_ := ts | none
  finish Read.table ts <|> finish Read.failures ts <|>
    finish Read.oddTargets ts <|> all Read.oddFactory ts <|>
    all Read.encode ts <|> all Read.target ts <|> all Read.subarray ts

end JsProof.Test262.Uint8Hex
