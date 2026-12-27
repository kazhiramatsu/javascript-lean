import Test262TypedArrayDirectResize
import Test262TypedArrayDirectBig

/-! Closed scripts with actual Reflect.set target and receiver bindings,
an incrementing conversion method, or a resize inside valueOf. All
references and the exact counter lvalue are checked. Postfix ++ and
return obey the line restrictions of the shared scanner. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.TypedArrayDirectWrite
open TypedArrayBrands (Tokens Reader)
open TypedArrayDetach.Parser (declaration distinct)
open AccessorScripts.Parser (endAssertion)
open TypedArrayIndex.Parser (key literal)

abbrev lexAll := TypedArrayResizeScan.lexAll

inductive Program where
  | forward (p : Forward)
  | growth (p : Growth)
  | series (p : Series)
  deriving Repr, Lean.ToExpr

namespace Parser

def plain (r : Recipient) (xs : Tokens) : Option ((Recipient × String × Nat) × Tokens) := do
  let (name,.word "new" :: .word "Int32Array" :: .lp :: .decimal size :: .rp ::
      .semi :: rest) ← declaration xs | none
  return ((r,name,size),rest)

def recipient (name : String) : Reader (Recipient × String × Nat)
  | .lc :: .rc :: .semi :: xs => plain .plain xs
  | .text value :: .semi :: xs => plain (.primitive value) xs
  | .word "new" :: .word "Int32Array" :: .lp :: .decimal size :: .rp :: .semi :: xs => do
    let (obj,.word "Object" :: .dot :: .word "create" :: .lp :: .word source :: .rp ::
        .semi :: rest) ← declaration xs | none
    guard (source == name)
    return ((.prototype,obj,size),rest)
  | _ => none

def increment : Reader (String × String × Nat)
  | .word mode :: .word count :: .gt :: .decimal 0 :: .semi :: xs => do
    guard (mode == "let" || mode == "var")
    let (value,.lc :: .word "valueOf" :: .lp :: .rp :: .lc :: .word slot :: .question ::
      .semi :: .word "return" :: .decimal x :: .semi :: .rc :: .rc :: .semi :: rest) ←
        declaration xs | none
    guard (slot == count && decide (x ≤ 4096))
    return ((count,value,x),rest)
  | _ => none

def reflect (obj value receiver : String) : Reader Objects.Key
  | .word "assert" :: .lp :: .word "Reflect" :: .dot :: .word "set" :: .lp ::
      .word base :: .comma :: xs => do
    let (k,.comma :: .word input :: .comma :: .word self :: .rp :: tail) ← key xs | none
    guard (base == obj && input == value && self == receiver)
    return (k,← endAssertion tail)
  | _ => none

def observed (count : String) : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .comma ::
      .decimal n :: tail => do
    guard (name == count && decide (n ≤ 4096))
    return (n,← endAssertion tail)
  | _ => none

def readValue (r : Recipient) (receiver value : String) : Tokens → Option (Option Objects.Key)
  | [] => some none
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .lb :: xs => do
    let .plain := r | none
    let (k,.rb :: .comma :: .word rhs :: tail) ← key xs | none
    let [] ← endAssertion tail | none
    guard (receiver == name && rhs == value)
    return some k
  | _ => none

def forwarding (receiver : String) (xs : Tokens) : Option Forward := do
  let ((r,obj,size),xs) ← recipient receiver xs
  let ((count,x,n),xs) ← increment xs
  guard (distinct [receiver,obj,count,x])
  let (k,xs) ← reflect obj x receiver xs
  let (calls,tail) ← observed count xs
  return ⟨r,size,n,k,calls,← readValue r receiver x tail⟩

def length (view : String) : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word src :: .dot ::
      .word "length" :: .comma :: .decimal n :: tail => do
    guard (view == src && decide (n ≤ 64))
    return (n,← endAssertion tail)
  | _ => none

def trackingView (buffer : String) (xs : Tokens) : Option ((String × String × Objects.Key) × Tokens) := do
  let (view,.word "new" :: .word "Int8Array" :: .lp :: .word owner :: .rp :: .semi :: xs) ←
    declaration xs | none
  guard (buffer == owner)
  let (index,xs) ← declaration xs
  let (k,.semi :: rest) ← key xs | none
  return ((view,index,k),rest)

def convert (buffer : String) (xs : Tokens) : Option ((String × Nat × Nat) × Tokens) := do
  let (x,.lc :: .word "valueOf" :: .lp :: .rp :: .lc :: .word src :: .dot ::
    .word "resize" :: .lp :: .decimal size :: .rp :: .semi :: .word "return" ::
    .decimal value :: .semi :: .rc :: .rc :: .semi :: rest) ← declaration xs | none
  guard (src == buffer && decide (size ≤ 64 ∧ value ≤ 4096))
  return ((x,size,value),rest)

def resizing (buffer : String) : Tokens → Option Growth
  | .decimal initial :: .comma :: .lc :: .word "maxByteLength" :: .colon ::
      .decimal limit :: .rc :: .rp :: .semi :: xs => do
    let ((view,index,k),xs) ← trackingView buffer xs
    let ((value,request,returned),xs) ← convert buffer xs
    guard (distinct [buffer,view,index,value] && decide (initial ≤ 64 ∧ limit ≤ 64))
    let (before,.word dest :: .lb :: .word sub :: .rb :: .gt :: .word rhs :: .semi :: xs) ←
      length view xs | none
    guard (view == dest && sub == index && rhs == value)
    let (after,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word src :: .lb :: xs) ←
      length view xs | none
    guard (src == view)
    let (readKey,.rb :: .comma :: xs) ← key xs | none
    let (expected,rest) ← literal xs
    let [] ← endAssertion rest | none
    return ⟨initial,limit,request,k,returned,before,after,readKey,expected⟩
  | _ => none

end Parser
end JsProof.Test262.TypedArrayDirectWrite
