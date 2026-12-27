import Test262RegexpFlagRealmRun
import Test262BigIntMethodRealmRead

/-! A single fresh global, two captured getters and distinct safe
bindings. Resolve constructor, callee and receiver independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.RegexpFlagRealm
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

structure Names where
  primary : String
  secondary : String
  realm : String
  proto : String

def header (ts : Tokens) : Option ((Pair × Names) × Tokens) := do
  let (b,rest) ← RegexpFlagProperty.Parser.snapshot ts
  guard b.extracted
  let .flag f := b.site | none
  let (realm,.word "var" :: .word proto :: .gt :: .word src :: .dot :: .word "RegExp" ::
      .dot :: .word "prototype" :: .semi :: more) ← BigIntMethodRealm.global rest | none
  guard (realm = src ∧ b.name ≠ realm)
  guard (Realm.scriptIdentifier proto && proto != realm && proto != b.name)
  let .word "var" :: .word name :: .gt :: .word "Object" :: .dot ::
      .word "getOwnPropertyDescriptor" :: .lp :: .word alias :: .comma ::
      .text k :: .rp :: .dot :: .word "get" :: .semi :: tail := more | none
  guard (alias = proto)
  guard (Realm.scriptIdentifier name && ![b.name,realm,proto].contains name)
  let .flag g ← RegexpFlagProperty.Parser.resolve k | none
  return ((⟨f,g⟩,⟨b.name,name,realm,proto⟩),tail)

def expected (env : Names) : Reader Side
  | .word "TypeError" :: xs => some (.here,xs)
  | .word name :: .dot :: .word "TypeError" :: xs =>
    if env.realm = name then some (.there,xs) else none
  | _ => none

def receiver (env : Names) : Reader Side
  | .word "RegExp" :: .dot :: .word "prototype" :: xs => some (.here,xs)
  | .word name :: xs => if env.proto = name then some (.there,xs) else none
  | _ => none

def callee (env : Names) (name : String) : Option Side :=
  if env.primary = name then some .here
  else if env.secondary = name then some .there else none

def assertion (env : Names) : Reader Trial
  | .word "assert" :: .dot :: .word "throws" :: .lp :: xs => do
    let (required,.comma :: .word "function" :: .lp :: .rp :: .lc ::
        .word name :: .dot :: .word "call" :: .lp :: more) ← expected env xs | none
    let (arg,.rp :: tail) ← receiver env more | none
    return (⟨← callee env name,arg,required⟩,← close none (← blockEnd tail))
  | _ => none

def all (env : Names) : Nat → Tokens → Option (List Trial)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,rest) ← assertion env ts
    return a :: (← all env n rest)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((flags,env),xs) ← Parser.header (ts.map (·.kind))
  guard (!xs.isEmpty)
  return ⟨flags,← Parser.all env ts.length xs⟩

end JsProof.Test262.RegexpFlagRealm
