import Test262Uint8DecodeDirect

/-!
The two nested maps on illegal text expand every callback invocation in source order. The whitespace, RFC test-vector and illegal-input harnesses use distinct productions.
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

open Uint8Hex.Read (first second len label)

def factory (rows : List (Text × List Nat)) : Parser Program := fun ts => do
  let args := [.word "arr",.comma] ++ second
  let tail ← take (Uint8Store.Read.bind "arr" ++ fromCall ++ first ++ [.rp,.semi] ++
    same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "arr",.rp,
      .comma,.word "Uint8Array",.dot,.word "prototype"] ++ label ++
    same ++ [.word "arr"] ++ len ++ [.comma] ++ second ++ len ++ label ++
    same ++ [.word "arr",.dot,.word "buffer",.dot,.word "byteLength",.comma] ++
      second ++ len ++ label ++ Uint8Store.Read.compare ++ args ++ label ++ close) ts
  return (rows.map (fun item => ⟨⟨none,item.1,none,[]⟩,.fresh item.2⟩),tail)

def into (rows : List (Text × List Nat)) : Parser Program := fun ts => do
  let (init,t) ← vector (← take (Uint8Store.Read.bind "allFF") ts)
  let t ← take ([.semi] ++ Uint8Store.Read.bind "target" ++ allocate ++ [.word "allFF",.rp,.semi] ++
    Uint8Store.Read.bind "result" ++ setCall "target" ++ first ++ [.rp,.semi] ++
    same ++ [.word "result",.dot,.word "read",.comma] ++ first ++ len ++ [.rp,.semi] ++
    same ++ [.word "result",.dot,.word "written",.comma] ++ second ++ len ++ [.rp,.semi] ++
    Uint8Store.Read.bind "expected" ++ second ++ [.dot,.word "concat",.lp,.word "allFF",.dot,
      .word "slice",.lp] ++ second ++ len ++ [.rp,.rp]) t
  let t ← take (Uint8Store.Read.compare ++ [.word "target",.comma,.word "expected"] ++ label ++ close)
    (← endStmt t)
  return (rows.map (fun (s,xs) => ⟨⟨some (.full init),s,none,[]⟩,
    .result ⟨s.length,xs.length⟩ (xs ++ init.drop xs.length) none⟩),t)

def table : Parser Program := fun ts => do
  let (rows,t) ← array pair (← take (Uint8Store.Read.bind "standardBase64Vectors") ts)
  guard (!rows.isEmpty && rows.all (fun item => decide (item.1.length < 2^32)))
  let t ← take (loop "standardBase64Vectors" "pair") t
  factory rows t <|> into rows t


def labeled : Parser (Text × Text) := fun ts => do
  let (s,t) ← text (← take [.lb] ts)
  let (label,t) ← text (← take [.comma] t)
  guard (label.length < 2^32)
  return ((s,label),← take [.rb] t)

def whitespaceCase (rows : List (Text × Text)) : Parser Program := fun ts => do
  let (target,t) ← newTarget "target" ts
  let (r,t) ← counts (← take (Uint8Store.Read.bind "result" ++ setCall "target" ++ first ++ [.rp,.semi]) t)
  let (v,t) ← vector (← take (Uint8Store.Read.compare ++ [.word "target",.comma]) t)
  let t ← take ([.comma,str "ascii whitespace: ",.plus] ++ second ++ [.rp,.semi] ++ close) t
  return (rows.map (fun row => ⟨⟨some (.full target),row.1,none,[]⟩,.result r v none⟩),t)

def whitespaceCreate (rows : List (Text × Text)) : Parser Program := fun ts => do
  let (n,t) ← number (← take (Uint8Store.Read.bind "arr" ++ fromCall ++ first ++ [.rp,.semi] ++
    same ++ [.word "arr"] ++ len ++ [.comma]) ts)
  let (m,t) ← number (← take ([.rp,.semi] ++ same ++
    [.word "arr",.dot,.word "buffer",.dot,.word "byteLength",.comma]) t)
  let (v,t) ← vector (← take ([.rp,.semi] ++ Uint8Store.Read.compare ++ [.word "arr",.comma]) t)
  guard (v.length = n ∧ v.length = m)
  let t ← take ([.comma,str "ascii whitespace: ",.plus] ++ second ++ [.rp,.semi] ++ close) t
  return (rows.map (fun row => ⟨⟨none,row.1,none,[]⟩,.fresh v⟩),t)

def whitespace : Parser Program := fun ts => do
  let (rows,t) ← array labeled (← take (Uint8Store.Read.bind "whitespaceKinds") ts)
  guard (!rows.isEmpty)
  let t ← take (loop "whitespaceKinds" "pair") t
  whitespaceCase rows t <|> whitespaceCreate rows t

abbrev Callback := Option Target × Options

def illegalCase : Parser Callback := fun ts => do
  let t ← take throwsSyntax ts
  let (dst,t) ← match t with
    | ⟨.word "var",_⟩::_ => do
      let (data,t) ← newTarget "target" t
      pure (some (Target.full data),← take (setCall "target") t)
    | _ => do pure (none,← take fromCall t)
  let (opts,t) ← trailing (← take [.word "value"] t)
  let t ← take close (← endStmt (← take [.rp] t))
  return ((dst,opts),t)

def illegalBody : Nat → Parser (List Callback)
  | 0,_ => none
  | _+1,⟨.rc,line⟩::ts => some ([],⟨.rc,line⟩::ts)
  | n+1,ts => do
    let (x,t) ← illegalCase ts
    let (xs,t) ← illegalBody n t
    return (x::xs,t)

def illegal (ts : Tokens) : Option Program := do
  let (values,t) ← array text (← take (Uint8Store.Read.bind "illegal") ts)
  guard (!values.isEmpty)
  let (calls,t) ← illegalBody (t.length+1) (← take (loop "illegal" "value") t)
  guard (!calls.isEmpty && calls.length ≤ 8 && values.length ≤ 1024)
  let [] ← take close t | none
  return values.flatMap fun s => calls.map (fun c => ⟨⟨c.1,s,c.2,[]⟩,.thrown none⟩)

end Read

end JsProof.Test262.Uint8Decode
