import Test262AssignSyntax

/-! Parsing the supported arguments. Object literals have zero or one
own field. Additional fresh properties can be defined explicitly. Getter
and setter bodies come from a small closed grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.Assignments.Parser
open Values

abbrev Tokens := List Source.Kind
abbrev Reader (A : Type) := Tokens → Option (A × Tokens)

def atom : Reader Atom
  | .decimal n :: xs => if n ≤ 2^53 then some (.constant (.number (Number.ofNat n)),xs) else none
  | .text s :: xs => some (.constant (.text s),xs)
  | .word "null" :: xs => some (.constant .null,xs)
  | .word "undefined" :: xs => some (.constant .undef,xs)
  | .word "true" :: xs => some (.constant (.flag true),xs)
  | .word "false" :: xs => some (.constant (.flag false),xs)
  | .word "Symbol" :: .lp :: .rp :: xs => some (.symbol none,xs)
  | .word "Symbol" :: .lp :: .text s :: .rp :: xs => some (.symbol (some s),xs)
  | .word id :: xs => if localName id then some (.named id,xs) else none
  | _ => none

private def name : Reader Name
  | .word key :: xs => some (.string (ascii key),xs)
  | .text key :: xs => some (.string key,xs)
  | .lb :: .word "Symbol" :: .lp :: .rp :: .rb :: xs => some (.fresh,xs)
  | .lb :: .word id :: .rb :: xs => if localName id then some (.symbol id,xs) else none
  | _ => none

private def raised : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: .semi :: .rc :: xs => some xs
  | _ => none

private def getter : Reader Member
  | .lp :: .rp :: .lc :: .rc :: xs => some (.getEmpty,xs)
  | .lp :: .rp :: .lc :: body => do
    let rest ← raised body
    return (.getThrows,rest)
  | _ => none

private def setter : Reader Member
  | .lp :: .word "val" :: .rp :: .lc :: .word id :: .gt :: .word "val" :: .semi :: xs => do
    guard (id = "value1" ∨ id = "value2")
    match xs with
    | .rc :: rest => return (.setVar id false,rest)
    | body => return (.setVar id true,← raised body)
  | _ => none

private def entry : Reader Entry
  | .word "get" :: xs => do
    let (key,more) ← name xs
    let (body,rest) ← getter more
    return (⟨key,body,true,true⟩,rest)
  | .word "set" :: xs => do
    let (key,more) ← name xs
    let (body,rest) ← setter more
    return (⟨key,body,true,true⟩,rest)
  | xs => do
    let (key,.colon :: more) ← name xs | none
    let (v,rest) ← atom more
    return (⟨key,.data v true,true,true⟩,rest)

private def primary : Reader Primary
  | .word "new" :: .word "Object" :: .lp :: .rp :: xs => some (.object none,xs)
  | .lc :: .rc :: xs => some (.object none,xs)
  | .lc :: xs => do
    let (field,rest) ← entry xs
    match rest with
    | .comma :: .rc :: rest | .rc :: rest => return (.object (some field),rest)
    | _ => none
  | .lb :: xs => do
    let (v,.rb :: rest) ← atom xs | none
    return (.singleton v,rest)
  | xs => do
    let (a,rest) ← atom xs
    return (.atom a,rest)

private def defineKey : Reader Name
  | .text key :: xs => some (.string key,xs)
  | .word id :: xs => if localName id then some (.symbol id,xs) else none
  | _ => none

private def descriptor (key : Name) : Reader Entry
  | .word "writable" :: .colon :: .word "false" :: .rc :: xs =>
    some (⟨key,.data (.constant .undef) false,false,false⟩,xs)
  | .word "value" :: .colon :: xs => do
    let (v,.comma :: .word "enumerable" :: .colon :: .word "false" :: .rc :: more) ← atom xs | none
    return (⟨key,.data v false,false,false⟩,more)
  | .word "set" :: .colon :: .word "function" :: .lp :: .word "_" :: .rp :: .lc :: body => do
    let .rc :: rest ← raised body | none
    return (⟨key,.setThrows,false,false⟩,rest)
  | .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
      .word "log" :: .dot :: .word "push" :: .lp :: .text text :: .rp :: .rc :: .comma ::
      .word "enumerable" :: .colon :: .word "true" :: .comma ::
      .word "configurable" :: .colon :: .word "true" :: .comma :: .rc :: xs =>
    some (⟨key,.getLog text,true,true⟩,xs)
  | _ => none

private def integrity : String → Option Integrity
  | "freeze" => some .freeze
  | "seal" => some .seal
  | "preventExtensions" => some .prevent
  | _ => none

def input : Reader Input
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs => do
    let (o,.comma :: more) ← primary xs | none
    let (key,.comma :: .lc :: fields) ← defineKey more | none
    let (field,.rp :: rest) ← descriptor key fields | none
    return (.define o field,rest)
  | .word "Object" :: .dot :: .word operation :: .lp :: xs => do
    let kind ← integrity operation
    let (o,.rp :: rest) ← primary xs | none
    return (.restrict kind o,rest)
  | xs => do
    let (x,rest) ← primary xs
    return (.base x,rest)

private def inputs : Nat → Reader (List Input)
  | _, .rp :: rest => some ([],rest)
  | n+1, .comma :: xs => do
    let (x,more) ← input xs
    let (tail,rest) ← inputs n more
    return (x :: tail,rest)
  | _, _ => none

def assignment : Reader Assignment
  | .word "Object" :: .dot :: .word "assign" :: .lp :: xs => do
    let (target,more) ← input xs
    let (sources,rest) ← inputs more.length more
    return (⟨target,sources⟩,rest)
  | _ => none

end JsProof.Test262.Assignments.Parser
