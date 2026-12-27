import Test262PrimitiveDescriptorProbe
import Test262PrimitiveProto

/-! Data descriptor literals allow arbitrary field order and one
optional trailing comma. Repetition, computed expressions, accessors
and helper options are excluded. Every prior read targets the same site. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000

namespace JsProof.Test262.PrimitiveDescriptor.Parser
open PrimitiveSurface
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)
open PrimitiveProto (path)

def want : Reader Expected
  | .text t :: xs => some (.literal t,xs)
  | .word x :: xs => do return (.reference (← entry x),xs)
  | _ => none

def access : Reader Field
  | .dot :: .word "constructor" :: xs => some (.constructorName,xs)
  | .lb :: .word "Symbol" :: .dot :: .word "toStringTag" :: .rb :: xs =>
    some (.stringTag,xs)
  | _ => none

def propertyKey : Reader Field
  | .text t :: xs =>
    if t = Assignments.ascii "constructor" then some (.constructorName,xs) else none
  | .word "Symbol" :: .dot :: .word "toStringTag" :: xs => some (.stringTag,xs)
  | _ => none

def direct : Reader (Site × Expected)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (p,xs) ← path xs
    let (f,.comma :: xs) ← access xs | none
    let (e,tail) ← want xs
    return ((⟨p,f⟩,e),← close none tail)
  | _ => none

def instanceRead : Reader (Site × Expected)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .lp :: .word "new" ::
      .word name :: .lp :: .rp :: .rp :: .dot :: .word "constructor" :: .comma :: xs => do
    let site : Site := ⟨⟨← entry name,true⟩,.constructorName⟩
    guard site.collection
    let (value,tail) ← want xs
    return ((site,value),← close none tail)
  | _ => none

structure Fields where
  value : Option Expected := none
  writable : Option Bool := none
  enumerable : Option Bool := none
  configurable : Option Bool := none

def flag : Reader Bool
  | .word "true" :: xs => some (true,xs)
  | .word "false" :: xs => some (false,xs)
  | _ => none

def field (f : Fields) : Reader Fields
  | .word "value" :: .colon :: xs => do
    guard f.value.isNone
    let (v,tail) ← want xs
    return ({f with value := some v},tail)
  | .word "writable" :: .colon :: xs => do
    guard f.writable.isNone
    let (b,tail) ← flag xs
    return ({f with writable := some b},tail)
  | .word "enumerable" :: .colon :: xs => do
    guard f.enumerable.isNone
    let (b,tail) ← flag xs
    return ({f with enumerable := some b},tail)
  | .word "configurable" :: .colon :: xs => do
    guard f.configurable.isNone
    let (b,tail) ← flag xs
    return ({f with configurable := some b},tail)
  | _ => none

def fields : Nat → Fields → Reader Fields
  | _,f,.rc :: .rp :: xs => some (f,xs)
  | 0,_,_ => none
  | n+1,f,xs => do
    let (next,rest) ← field f xs
    match rest with
    | .rc :: .rp :: tail => return (next,tail)
    | .comma :: tail => fields n next tail
    | _ => none

def verify : Reader (Site × Fields)
  | .word "verifyProperty" :: .lp :: xs => do
    let (p,.comma :: xs) ← path xs | none
    let (k,.comma :: .lc :: xs) ← propertyKey xs | none
    let s : Site := ⟨p,k⟩
    guard s.supported
    let (desc,rest) ← fields 4 {} xs
    let tail := match rest with | .semi :: t => t | t => t
    return ((s,desc),tail)
  | _ => none

def branch : Tokens → Option Tokens
  | .word "var" :: .word idn :: .gt :: .word "WeakRef" :: .dot :: .word "prototype" ::
      .dot :: .word "hasOwnProperty" :: .lp :: .text t :: .rp :: .semi ::
      .word "if" :: .lp :: .word name :: .rp :: .lc :: xs => do
    guard (Realm.scriptIdentifier idn && idn == name)
    guard (t = Assignments.ascii "constructor")
    return xs
  | _ => none

def aliasDeclaration : Reader String
  | .word "var" :: .word name :: .gt :: .word "Object" :: .dot :: .word "getPrototypeOf" ::
      .lp :: .word "new" :: .word "Set" :: .lp :: .rp :: .rp :: .semi :: xs => do
    guard (Realm.scriptIdentifier name)
    return (name,xs)
  | _ => none

def aliasBody (name : String) : Tokens → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word prior :: .lb ::
      .word "Symbol" :: .dot :: .word "toStringTag" :: .rb :: .comma :: xs => do
    let (expected,xs) ← want xs
    let .word "verifyProperty" :: .lp :: .word name' :: .comma ::
      .word "Symbol" :: .dot :: .word "toStringTag" :: .comma :: .lc :: tail ← close none xs | none
    guard (name = prior ∧ name = name')
    let (f,rest) ← fields 4 {} tail
    let finished : Bool := match rest with | [] | [.semi] => true | _ => false
    guard finished
    return ⟨fromSet,some expected,none,f.value,← f.writable,← f.enumerable,
      ← f.configurable,false,true⟩
  | _ => none

def packet (s : Site) (f : Fields) (first second : Option Expected) (guarded : Bool) :
    Option Program := do
  return ⟨s,first,second,f.value,← f.writable,← f.enumerable,← f.configurable,guarded,false⟩

def read (xs : Tokens) : Option Program := do
  if let some (name,tail) := aliasDeclaration xs then return ← aliasBody name tail
  if let some ts := branch xs then
    let ((s,f),[.rc]) ← verify ts | none
    guard (s = weakSite)
    return ← packet s f none none true
  if let some ((s,first),tail) := direct xs then
    if let some ((other,second),rest) := instanceRead tail then
      let ((actual,f),[]) ← verify rest | none
      guard (other = s ∧ actual = s)
      return ← packet s f (some first) (some second) false
    let ((actual,f),[]) ← verify tail | none
    guard (actual = s)
    return ← packet s f (some first) none false
  let ((s,f),[]) ← verify xs | none
  packet s f none none false

end JsProof.Test262.PrimitiveDescriptor.Parser
