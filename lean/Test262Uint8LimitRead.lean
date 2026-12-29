import Test262Uint8LimitLex

/-!
The outer and inner arrays are fresh dense arrays. The two messages use the current primitive string bindings. Each shorthand property refers exactly to the inner loop variable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Limit
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Objects.Buffers.Move JsProof.Objects.DataViews
open Uint8Decode (Request Called)

open JsProof.Test262.Runtime (Lexeme Tokens)
open Uint8Store.Read (Parts str take bind text number octet same allocate throwsSyntax)

open Uint8Store.Read (Parser)
namespace Read

def forOf (name : String) : Parser (List Text) := fun ts => do
  let head := [.word "for",.lp,.word "var",.word name,.word "of"]
  let (items,t) ← Uint8Store.Read.array text (← take head ts)
  guard (!items.isEmpty && items.length ≤ 64 &&
    items.all (fun x => decide (x.length ≤ 2^32)))
  return (items,← take [.rp,.lc] t)

def table (name : String) : Parser Table := fun ts => do
  let (rows,t) ← forOf name ts
  let (modes,t) ← forOf "lastChunkHandling" t
  return (⟨rows,modes⟩,t)

def applyTo (name : String) : Parts :=
  Uint8Decode.Read.setCall "u8" ++ [.word name,.comma,.lc,.word "lastChunkHandling",.rc,.rp,.semi]

def invalid : Parser Table := fun ts => do
  let (p,t) ← table "invalid" ts
  let t ← take (throwsSyntax ++ applyTo "invalid" ++ [.rc,.comma,
    .word (Label.reject.literal "invalid"),.rp,.semi,.rc,.rc]) t
  return (p,t)

def assertion (name : String) (x : Parts) (label : Label) : Parser Nat := fun ts => do
  let (n,t) ← number (← take (same ++ x ++ [.comma]) ts)
  guard (n < 2^53)
  return (n,← take [.comma,.word (label.literal name),.rp,.semi] t)

def report (name : String) : Parser Report := fun ts => do
  let t ← take (Uint8Store.Read.bind "result" ++ applyTo name) ts
  let (n,t) ← assertion name [.word "result",.dot,.word "read"] .read t
  let (w,t) ← assertion name [.word "result",.dot,.word "written"] .write t
  return (⟨n,w⟩,t)

def atIndex (i : Nat) (label : Label) : Parser Nat := fun ts => do
  let (n,t) ← assertion "valid" [.word "u8",.lb,.number i,.rb] label ts
  guard (n < 256)
  return (n,t)

def blank (ts : Tokens) : Option Program := do
  let (p,t) ← table "string" ts
  let (r,t) ← report "string" t
  let [] ← take [.rc,.rc] t | none
  return .empty p r

def filled (ts : Tokens) : Option Program := do
  let (bad,t) ← invalid ts
  let (good,t) ← table "valid" t
  let t ← take [.word "u8",.dot,.word "fill",.lp,.number 0,.rp,.semi] t
  let (r,t) ← report "valid" t
  let (x,t) ← atIndex 0 .at0 t
  let (y,t) ← atIndex 1 .at1 t
  let (z,t) ← atIndex 2 .at2 t
  let [] ← take [.rc,.rc] t | none
  return .full bad good r [x,y,z]

end Read

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← number (← take (Uint8Store.Read.bind "u8" ++ allocate) ts)
  let t ← take [.rp,.semi] t
  match n with
  | 0 => Read.blank t
  | 3 => Read.filled t
  | _ => none

end JsProof.Test262.Uint8Limit
