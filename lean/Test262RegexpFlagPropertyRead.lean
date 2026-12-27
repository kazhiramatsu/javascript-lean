import Test262RegexpFlagPropertyCheck

/-! Parse one descriptor alias or one direct getter alias. Only that
binding and the designated RegExp.prototype property are legal targets.
The final descriptor literal uses the common pure property field parser. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14500

namespace JsProof.Test262.RegexpFlagProperty
namespace Parser
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

def resolve (k : Text) : Option Site :=
  if k = Assignments.ascii "flags" then some .flags
  else (RegExpFlags.order.find? (fun f => Assignments.ascii f.spelling == k)).map Site.flag

structure Binding where
  site : Site
  name : String
  extracted : Bool

def snapshot : Reader Binding
  | .word "var" :: .word name :: .gt :: .word "Object" :: .dot ::
      .word "getOwnPropertyDescriptor" :: .lp :: .word "RegExp" :: .dot ::
      .word "prototype" :: .comma :: .text key :: .rp :: more => do
    guard (Realm.scriptIdentifier name)
    let s ← resolve key
    match more with
    | .semi :: xs => return (⟨s,name,false⟩,xs)
    | .dot :: .word "get" :: .semi :: xs => return (⟨s,name,true⟩,xs)
    | _ => none
  | _ => none

def metadataField (k : Text) : Option Meta :=
  if k = Assignments.ascii "name" then some .name
  else if k = Assignments.ascii "length" then some .length else none

def fn (b : Binding) : Tokens → Option Tokens
  | .word name :: xs => do
    guard (b.name = name)
    if b.extracted then return xs
    let .dot :: .word "get" :: more := xs | none
    return more
  | _ => none

def field (b : Binding) : Reader Field
  | .word "typeof" :: xs => do
    let .comma :: tail ← fn b xs | none
    return (.getterType,tail)
  | ts => do
    if let some (.dot :: .word name :: .comma :: tail) := fn b ts then
      match name with
      | "name" => return (.metadata .name,tail)
      | "length" => return (.metadata .length,tail)
      | _ => none
    let .word subject :: .dot :: .word key :: .comma :: xs := ts | none
    guard (!b.extracted && b.name == subject)
    match key with
    | "set" => return (.setter,xs)
    | "enumerable" => return (.enumerable,xs)
    | "configurable" => return (.configurable,xs)
    | _ => none

def probes (b : Binding) : Nat → Reader (List Probe)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs := ts | return ([],ts)
    let (f,more) ← field b xs
    let (d,rest) ← BigIntConversion.Parser.literal more
    let (others,tail) ← probes b n (← close none rest)
    return (⟨f,d⟩ :: others,tail)

def target (b : Binding) : Reader Focus
  | .word "RegExp" :: .dot :: .word "prototype" :: .comma :: .text key :: xs => do
    guard (key = Assignments.ascii b.site.spelling)
    return (.owner,xs)
  | ts => do
    let .comma :: .text k :: xs ← fn b ts | none
    return (.function (← metadataField k),xs)

def read (ts : Tokens) : Option Program := do
  let (b,xs) ← snapshot ts
  let (tests,.word "verifyProperty" :: .lp :: more) ← probes b ts.length xs | none
  let (goal,.comma :: .lc :: rest) ← target b more | none
  let desc ← SymbolDescriptor.Parser.readFields 4 {} rest
  return ⟨b.site,tests,goal,desc.value,desc.writable,← desc.enumerable,← desc.configurable⟩

end Parser

theorem Parser.unique (s : Site) : Parser.resolve (Assignments.ascii s.spelling) = some s := by
  cases s with
  | flags => rfl
  | flag f => cases f <;> rfl

abbrev lexAll := DataViewNumericScan.lexAll

def parse (ts : Lex.Tokens) := Parser.read (ts.map (·.kind))

end JsProof.Test262.RegexpFlagProperty
