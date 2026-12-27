import Test262TypedArrayIndexSyntax

/-! Dense inputs, property observations and descriptor projections.
A captured descriptor may only be read after its binding. The interval
between capture and use contains no effects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.TypedArrayIndex.Parser
open Objects
open TypedArrayBrands (Reader Tokens)

abbrev Descriptors := List (String × Key)

def arguments (name : String) : Reader Key
  | .lp :: .word receiver :: .comma :: xs => do
    guard (receiver == name)
    let (k,.rp :: tail) ← key xs | none
    return (k,tail)
  | _ => none

def descriptor (name : String) : Reader Key
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: xs => arguments name xs
  | _ => none

def bindings (sample : String) : Nat → Reader Descriptors
  | 0,_ => none
  | n+1,.word "let" :: .word name :: .gt :: xs => do
    let (k,.semi :: xs) ← descriptor sample xs | none
    let (others,rest) ← bindings sample n xs
    return ((name,k) :: others,rest)
  | _+1,xs => some ([],xs)

def field : String → Option Access
  | "value" => some .value
  | "configurable" => some .configurable
  | "enumerable" => some .enumerable
  | "writable" => some .writable
  | _ => none

def target (sample : String) (locals : Descriptors) : Reader (Access × Key)
  | .word "Reflect" :: .dot :: .word "has" :: xs => do
    let (k,tail) ← arguments sample xs
    return ((.has,k),tail)
  | .word "Object" :: xs => do
    let (k,tail) ← descriptor sample (.word "Object" :: xs)
    return ((.descriptor,k),tail)
  | .word left :: .lb :: xs => do
    guard (left == sample)
    let (k,.rb :: tail) ← key xs | none
    return ((.read,k),tail)
  | .word left :: .dot :: .word member :: tail => do
    if left == sample then
      guard (member == "Infinity" || member == "NaN")
      return ((.read,.string (Assignments.ascii member)),tail)
    let (_,k) ← locals.find? (fun pair => pair.1 == left)
    return ((← field member,k),tail)
  | _ => none

def assertion (sample : String) (locals : Descriptors) : Reader Query
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let ((op,k),.comma :: xs) ← target sample locals xs | none
    let (expect,rest) ← literal xs
    let tail ← match rest with
      | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
      | _ => none
    return (⟨op,k,expect⟩,tail)
  | _ => none

def assertions (sample : String) (locals : Descriptors) : Nat → Reader (List Query)
  | 0,_ => none
  | _+1,.rc :: tail => some ([],tail)
  | n+1,xs => do
    let (q,rest) ← assertion sample locals xs
    let (others,tail) ← assertions sample locals n rest
    return (q :: others,tail)

def finish (via : Bool) : Tokens → Bool
  | [.rp,.semi] => via
  | [.comma,.word "null",.comma,.lb,.text tag,.rb,.rp,.semi] =>
    !via && decide (tag = Assignments.ascii "passthrough")
  | [.comma,.word "null",.comma,.word "null",.comma,.lb,.text tag,.rb,.rp,.semi] =>
    via && decide (tag = Assignments.ascii "immutable")
  | _ => false

end JsProof.Test262.TypedArrayIndex.Parser
