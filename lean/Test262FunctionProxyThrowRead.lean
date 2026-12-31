import Test262FunctionProxyThrowEvents
import Test262StringLiteralScan

/-! The Script accepts local and fresh foreign factories. The
only trap is get. Its handle is resolved after the factory returns. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionProxyThrow
open Objects Proxies
open ErrorRealm (Origin Fault Catch caught_iff wrong_realm)
open Proxies.Forward.Revocation (Store State created release revoke links cleared)
open ProxyForward (innerId handlerId targetId trapId otherId resultId objectProto functionProto)
open GeneratorMeta (key fn hidden str)
open ConstructorRealm (protoKey)

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

structure Program where
  site : Origin
  reply : Reply
  wanted : Values.Text
  expected : Fault
  deriving Lean.ToExpr

def lines : Lex.Tokens → Bool
  | [] | [_] => true
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _::ts => lines ts

def origin : Tokens → Origin × Tokens
  | .word "var" :: .word "other" :: .gt :: .word "$262" :: .dot ::
    .word "createRealm" :: .lp :: .rp :: .dot :: .word "global" :: .semi :: ts =>
    (.other,ts)
  | ts => (.caller,ts)

def tail : Tokens → Option (Reply × Tokens)
  | .rc :: .rc :: .semi :: ts => some (.implicit,ts)
  | .word "return" :: .word "null" :: .semi :: .rc :: .rc :: .semi :: ts =>
      some (.null,ts)
  | .word "return" :: .word "handle" :: .semi :: .rc :: .rc :: .semi :: ts =>
      some (.handle,ts)
  | _ => none

def handler : Tokens → Option (Reply × Tokens)
  | .word "var" :: .word "handlers" :: .gt :: .lc :: .word "get" :: .colon ::
    .word "function" :: .lp :: .rp :: .lc :: .word "handle" :: .dot ::
    .word "revoke" :: .lp :: .rp :: .semi :: ts => tail ts
  | _ => none

def base (r : Origin) : Tokens → Option Tokens
  | .word "var" :: .word "handle" :: .gt :: ts =>
    match r,ts with
    | .caller,_ => some ts
    | .other,.word "other" :: .dot :: ys => some ys
    | _,_ => none
  | _ => none

def factory : Tokens → Option Tokens
  | .word "Proxy" :: .dot :: .word "revocable" :: .lp :: .word "function" ::
    .lp :: .rp :: .lc :: .rc :: .comma :: .word "handlers" :: .rp :: .semi ::
    .word "var" :: .word "f" :: .gt :: .word "handle" :: .dot :: .word "proxy" ::
    .semi :: ts => some ts
  | _ => none

def kind : Tokens → Option (Values.Text × Tokens)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
    .word "f" :: .comma :: .text s :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "throws" :: .lp :: ts => some (s,ts)
  | _ => none

def fault (r : Origin) : Tokens → Option (Fault × Tokens)
  | .word "TypeError" :: ts => some (⟨.caller,.typeError⟩,ts)
  | .word "ReferenceError" :: ts => some (⟨.caller,.referenceError⟩,ts)
  | .word "other" :: .dot :: .word "TypeError" :: ts =>
    if r = .other then some (⟨.other,.typeError⟩,ts) else none
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (lines ts)
  let (r,xs) := origin (ts.map Lex.Token.kind)
  let (reply,ys) ← handler xs
  let (s,zs) ← kind (← factory (← base r ys))
  let (e,[.comma,.word "function",.lp,.rp,.lc,.word "new",.word "f",.lp,.rp,.semi,
    .rc,.rp,.semi]) ← fault r zs | none
  return ⟨r,reply,s,e⟩

end JsProof.Test262.FunctionProxyThrow
