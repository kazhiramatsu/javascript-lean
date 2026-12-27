import Test262TypedArrayIndexWorld
import Test262TypedArrayResizeScan

/-! Read numeric property keys as UTF-16. A numeric bracket expression
first goes through Number::toString. The string "-0" takes a different
route from the numeric expression -0. The optional shared prototype
setup installs fresh data properties or throwing getters only. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.TypedArrayIndex
open Objects
open Values (Datum Number)
open TypedArrayBrands (Reader Tokens)
open TypedArrayFamily (Family)

abbrev lexAll := TypedArrayResizeScan.lexAll

namespace Parser

def numericKey (negative : Bool) (n : Nat) : Option Key := do
  guard (n ≤ 4096)
  let value := if !negative then Number.ofNat n
    else if n = 0 then Number.negZero else Number.ofInt (-Int.ofNat n)
  return .string (← NumberText.render value)

def key : Reader Key
  | .text value :: xs => some (.string value,xs)
  | .decimal n :: xs => do return (← numericKey false n,xs)
  | .sign true :: .decimal n :: xs => do return (← numericKey true n,xs)
  | _ => none

def literal : Reader Datum
  | .word "undefined" :: xs => some (.undef,xs)
  | .word "true" :: xs => some (.flag true,xs)
  | .word "false" :: xs => some (.flag false,xs)
  | .text units :: xs => some (.text units,xs)
  | .decimal n :: xs => if n ≤ 4096 then some (.number (.ofNat n),xs) else none
  | .bigint n :: xs => if n.natAbs ≤ 4096 then some (.big n,xs) else none
  | _ => none

def throwing : Tokens → Option Tokens
  | .lc :: .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ ::
    .rp :: .semi :: .rc :: .rc :: rest => some rest
  | _ => none

def install (proto desc : Option String) : Reader Override
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word alias ::
    .comma :: xs => do
    guard (proto == some alias)
    let (k,.comma :: xs) ← key xs | none
    let after ← match desc,xs with
      | some name,.word arg :: xs => if name == arg then some xs else none
      | none,xs => throwing xs
      | _,_ => none
    let .rp :: .semi :: rest := after | none
    return (⟨k,.throwing 0⟩,rest)
  | .word "TypedArray" :: .dot :: .word "prototype" :: .lb :: xs => do
    let (k,.rb :: .gt :: xs) ← key xs | none
    let (v,.semi :: rest) ← literal xs | none
    return (⟨k,.data v⟩,rest)
  | _ => none

def startup (proto desc : Option String) : Nat → Reader (List Override)
  | 0,_ => none
  | n+1,xs => do
    let some (entry,rest) := install proto desc xs | return ([],xs)
    let (others,tail) ← startup proto desc n rest
    return (entry :: others,tail)

def globals : Reader (List Override × List String)
  | .word "var" :: .word proto :: .gt :: .word "TypedArray" :: .dot ::
    .word "prototype" :: .semi :: xs => do
    let (desc,xs) ← match xs with
      | .word "var" :: .word name :: .gt :: xs => do
        let .semi :: rest ← throwing xs | none
        some (some name,rest)
      | xs => some (none,xs)
    let (ops,tail) ← startup (some proto) desc (xs.length+1) xs
    guard (!ops.isEmpty)
    return ((ops,proto :: desc.toList),tail)
  | xs => do
    let (ops,tail) ← startup none none (xs.length+1) xs
    return ((ops,[]),tail)

def zero (family : Family) : Datum :=
  if family = .big then .big 0 else .number .posZero

def cell (family : Family) : Reader Datum
  | .decimal n :: xs => do
    guard (family == .numeric && decide (n ≤ 127))
    return (.number (.ofNat n),xs)
  | .bigint n :: xs => do
    guard (family == .big && decide (n.natAbs ≤ 127))
    return (.big n,xs)
  | _ => none

def cells (family : Family) : Nat → Reader (List Datum)
  | 0,_ => none
  | n+1,xs => do
    let (x,rest) ← cell family xs
    match rest with
    | .rb :: tail => return ([x],tail)
    | .comma :: tail =>
      let (xs,tail) ← cells family n tail
      return (x :: xs,tail)
    | _ => none

def argument (family : Family) : Reader (List Datum)
  | .lb :: xs => cells family 8 xs
  | .decimal n :: xs => if n ≤ 8 then some (List.replicate n (zero family),xs) else none
  | _ => none

def ctor (family : Family) (name : String) (maker : Option String) :
    Reader (List Datum)
  | .word "new" :: .word key :: .lp :: xs => do
    guard (key == name)
    match maker,xs with
    | none,xs =>
      let (data,.rp :: .semi :: tail) ← argument family xs | none
      return (data,tail)
    | some make,.word arg :: .lp :: xs =>
      guard (arg == make)
      let (data,.rp :: .rp :: .semi :: tail) ← argument family xs | none
      return (data,tail)
    | _,_ => none
  | _ => none

end Parser
end JsProof.Test262.TypedArrayIndex
