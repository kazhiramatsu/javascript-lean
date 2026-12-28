import Test262RegExpBirthRun
import Test262RegExpModifierRead
import Test262RegExpKindQuery
import Test262GlobalNames

/-! Validate both the live predicate and the skipped diagnostic
expression. A different operator, receiver, key, or constructor in
either expression cannot supply a matching observation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpBirth.Parser
open TypedArrayBrands (Tokens Reader)
open Objects.RegExpFlags (Flag order)
open RegExpKind.Parser (expected family)
open RegExpModifier.Parser (source)

def declaration : Reader Binding
  | .word "var" :: .word name :: .gt :: ts => do
    guard (Realm.scriptIdentifier name)
    let (s,.semi :: xs) ← source ts | none
    return (⟨name,s⟩,xs)
  | _ => none

def message : Tokens → Option Tokens
  | .rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .sign false :: .lp :: ts => some ts
  | _ => none

def field (n : String) : Reader Flag
  | .word obj :: .dot :: .word prop :: ts => do
    guard (n = obj)
    let f ← order.find? (fun f => f.spelling == prop)
    return (f,ts)
  | _ => none

def flag (name : String) : Reader Probe
  | .word "if" :: .lp :: ts => do
    let (f,.word "!==" :: xs) ← field name ts | none
    let (b,xs) ← expected xs
    let (again,.rp :: .rp :: .semi :: .rc :: rest) ← field name (← message xs) | none
    guard (f = again)
    return (⟨f,b⟩,rest)
  | _ => none

def flags (name : String) : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | k+1,ts => do
    let (q,xs) ← flag name ts
    return q :: (← flags name k xs)
  | _,_ => none

def lineage : Reader (RegExpModifier.Source × RegExpKind.Family)
  | .lp :: ts => do
    let (s,.word "instanceof" :: .word ctor :: .rp :: rest) ← source ts | none
    return ((s,← family ctor),rest)
  | _ => none

def immediate : Tokens → Option Program
  | .word "if" :: .lp :: ts => do
    let ((s,f),.word "!==" :: xs) ← lineage ts | none
    let (b,xs) ← expected xs
    let ((again,ctor),[.rp,.rp,.semi,.rc]) ← lineage (← message xs) | none
    guard (s = again ∧ f = ctor)
    return .lineage s f b
  | _ => none

end JsProof.Test262.RegExpBirth.Parser
