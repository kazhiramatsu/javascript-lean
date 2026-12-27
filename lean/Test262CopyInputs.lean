import Test262CopySyntax

/-! Closed spread operands, literal members and getter bodies. Record
keys are single ASCII letters or digits, preventing accidental lookup
of inherited intrinsics or a special __proto__ definition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.CopyScripts.Parser
open Values Assignments.Parser

def localRecord (id : String) : Bool :=
  id == "o" || id == "o2" || id == "cthulhu"

def observedRecord (id : String) : Bool := id == "obj" || localRecord id

def safe : Text → Bool
  | [c] => decide (97 ≤ c ∧ c ≤ 122 ∨ 48 ≤ c ∧ c ≤ 57)
  | _ => false

def label : Reader Text
  | .word id :: xs => do
    let name := Assignments.ascii id
    guard (safe name)
    return (name,xs)
  | .text name :: xs => do
    guard (safe name)
    return (name,xs)
  | .decimal n :: xs => do
    guard (n < 10)
    return ([48+n],xs)
  | _ => none

def boolean : Reader Bool
  | .word "true" :: rest => some (true,rest)
  | .word "false" :: rest => some (false,rest)
  | _ => none

def literal : Reader Literal
  | .decimal n :: xs => some (.integer n,xs)
  | .sign true :: .decimal 0 :: xs => some (.negativeZero,xs)
  | .text text :: xs => some (.text text,xs)
  | .word "undefined" :: xs => some (.undef,xs)
  | .word "null" :: xs => some (.null,xs)
  | xs => do
    let (b,tail) ← boolean xs
    return (.flag b,tail)

private def value : Reader Input
  | .word "Symbol" :: .lp :: .text s :: .rp :: rest => some (.symbol s,rest)
  | xs => do
    if let .word id :: tail := xs then
      if localRecord id then return (.ref id,tail)
    let (lit,tail) ← literal xs
    return (.constant lit,tail)

private def updates (id : String) : Nat → Reader (List (Text × Literal))
  | _, .rc :: rest => some ([],rest)
  | n+1, .word dst :: .dot :: .word key :: .gt :: xs => do
    let name := Assignments.ascii key
    guard (dst = id ∧ safe name = true)
    let (v,.semi :: more) ← literal xs | none
    let (tail,rest) ← updates id n more
    return ((name,v) :: tail,rest)
  | _,_ => none

def push : Reader Getter
  | .word "calls" :: .dot :: .word "push" :: .lp :: xs => do
    let (v,.rp :: rest) ← literal xs | none
    match rest with
    | .semi :: .rc :: tail | .rc :: tail => return (.push v,tail)
    | _ => none
  | _ => none

private def getter : Reader Getter
  | .word "return" :: .bang :: .word "getterCallCount" :: .semi :: .rc :: xs =>
    some (.count,xs)
  | .word "return" :: xs => do
    let (lit,.semi :: .rc :: tail) ← literal xs | none
    return (.read lit,tail)
  | .word "executedGetter" :: .gt :: .word "true" :: .semi :: .rc :: xs =>
    some (.mark,xs)
  | .word "delete" :: .word id :: .dot :: .word key :: .semi :: xs => do
    let name := Assignments.ascii key
    guard (localRecord id && safe name)
    let (writes,tail) ← updates id xs.length xs
    return (.change id name writes,tail)
  | xs => push xs

private def spreadValue : Reader Input
  | .word "undefined" :: xs => some (.constant .undef,xs)
  | .word "null" :: xs => some (.constant .null,xs)
  | .word id :: xs => if localRecord id then some (.ref id,xs) else none
  | _ => none

private def entry : Reader Entry
  | .dot :: .dot :: .dot :: xs => do
    let (fromValue,tail) ← spreadValue xs
    return (.spread fromValue,tail)
  | .word "get" :: xs => do
    let (key,.lp :: .rp :: .lc :: body) ← label xs | none
    let (fn,tail) ← getter body
    return (.define key (.accessor fn),tail)
  | xs => do
    let (key,.colon :: more) ← label xs | none
    let (v,tail) ← value more
    return (.define key (.data v),tail)

private def fields : Nat → Reader (List Entry)
  | 0,_ => none
  | n+1,xs => do
    let (one,rest) ← entry xs
    match rest with
    | .rc :: tail => return ([one],tail)
    | .comma :: more =>
      let (others,tail) ← fields n more
      return (one :: others,tail)
    | _ => none

def entries : Reader (List Entry)
  | .lc :: .rc :: tail => some ([],tail)
  | .lc :: xs => fields xs.length xs
  | _ => none

private structure Attributes where
  member : Option Member := none
  writable : Option Bool := none
  enumerable : Option Bool := none
  configurable : Option Bool := none

private def propertyField (a : Attributes) : Reader Attributes
  | .word "value" :: .colon :: xs => do
    guard a.member.isNone
    let (lit,rest) ← literal xs
    return ({a with member := some (.data (.constant lit))},rest)
  | .word "get" :: .colon :: .lp :: .rp :: .question :: .lc :: xs => do
    guard a.member.isNone
    let (fn,rest) ← push xs
    return ({a with member := some (.accessor fn)},rest)
  | .word field :: .colon :: xs => do
    let (b,tail) ← boolean xs
    match field with
    | "writable" =>
      guard a.writable.isNone
      return ({a with writable := some b},tail)
    | "enumerable" =>
      guard a.enumerable.isNone
      return ({a with enumerable := some b},tail)
    | "configurable" =>
      guard a.configurable.isNone
      return ({a with configurable := some b},tail)
    | _ => none
  | _ => none

private def attributes (acc : Attributes) : Nat → Reader Attributes
  | 0, _ => none
  | n+1, xs => do
    let (a,rest) ← propertyField acc xs
    match rest with
    | .comma :: tail => attributes a n tail
    | .rc :: tail => return (a,tail)
    | _ => none

def descriptor (full : Bool) : Reader Property
  | .lc :: xs => do
    let (a,rest) ← attributes {} 4 xs
    let member ← a.member
    if full then
      let .data (.constant (.integer _)) := member | none
      guard (a.writable.isSome && a.enumerable.isSome && a.configurable.isSome)
    if let .accessor _ := member then guard a.writable.isNone
    return (⟨member,a.writable.getD false,a.enumerable.getD false,a.configurable.getD false⟩,rest)
  | _ => none

end JsProof.Test262.CopyScripts.Parser
