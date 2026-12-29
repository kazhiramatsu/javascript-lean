import Test262ProxyInspectRealm
import Test262ProxyUpdateRead

/-!
Passive descriptor literals have no duplicate fields and distinguish an
absent attribute from false. Only the explicit accessor forms below can
introduce callable descriptor members.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyInspect
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := ProxyForward.Tokens

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '/','('::'?'::':'::')'::'/'::','::rest => some (.word "/(?:)/",6,','::rest)
  | _,_ => ProxyUpdate.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Tokens) : Nat → List Char → Option Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    guard (decide (c.toNat < 128))
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩::rev) n tail

def lexAll (s : String) : Result Tokens :=
  let cs := bytes s
  if KeyedScan.safeLines cs && !cs.contains '\\' then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported proxy property token"
  else reject "syntax" "unsupported escape or line separator"



open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open ProxyQuery (getterId setterId regexp box extras sibling)
open Proxies.Forward
open ProxyUpdate (StoreM Memory)
open Objects.Properties (Fields)

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer nullish)
open ProxyUpdate.Read (quoted field literal)
open IteratorZip.Read (bool)

def attr (d : Fields) : Reader Fields := fun t => do
  let (name,t) ← word t
  let t ← take [.colon] t
  match name with
  | "value" =>
    guard d.value.isNone
    let (v,t) ← literal t
    return ({d with value := some v},t)
  | "writable" =>
    guard d.writable.isNone
    let (b,t) ← bool t
    return ({d with writable := some b},t)
  | "enumerable" =>
    guard d.enumerable.isNone
    let (b,t) ← bool t
    return ({d with enumerable := some b},t)
  | "configurable" =>
    guard d.configurable.isNone
    let (b,t) ← bool t
    return ({d with configurable := some b},t)
  | _ => none

def attrs (d : Fields) : Nat → Reader Fields
  | 0 => fun _ => none
  | fuel+1 => fun t => do
    if let some t := take [.rc] t then return (d,t)
    let (d,t) ← attr d t
    if let some t := take [.comma] t then return ← attrs d fuel t
    return (d,← take [.rc] t)

def fields : Reader Fields := fun t => do
  attrs {} 5 (← take [.lc] t)

def input (name owner : String) : Reader (Key × Fields) := fun t => do
  let t ← take [.word owner,.dot,.word "defineProperty",.lp,.word name,.comma] t
  let (k,t) ← quoted t
  let (d,t) ← fields (← take [.comma] t)
  return ((k,d),← take [.rp] t)

def object (name : String) (proxy : Bool) : Reader Action := fun t => do
  let ((k,d),t) ← input name "Object" t
  return (.define proxy k d .standard,← take [.semi] t)

def reflect (name : String) : Reader Action := fun t => do
  let t ← take [.word "assert",.lp] t
  let negative := take [.bang] t
  let ((k,d),t) ← input name "Reflect" (negative.getD t)
  return (.define true k d (.reflect negative.isNone),← endCheck t)

def result (first : Bool) : Reader Action := fun t => do
  let t ← if first then decl "result" t else take [.word "result",.eq] t
  let ((k,d),t) ← input "p" "Reflect" t
  let (b,t) ← bool (← take [.word "result",.comma] (← same (← take [.semi] t)))
  return (.define true k d (.reflect b),← endCheck t)

def equalTo (name : String) (proxy : Bool) : Reader Action := fun t => do
  let (k,t) ← quoted (← take [.word "verifyEqualTo",.lp,.word name,.comma] t)
  let (v,t) ← literal (← take [.comma] t)
  return (.equalTo proxy k v,← take [.rp,.semi] t)

def expected (binding : Bool) : Reader Probe := fun t => do
  if let some t := take [.word "undefined"] t then return (.missing,t)
  if let some t := take [.word "fooDescriptor"] t then
    guard binding
    return (.binding,t)
  let (d,t) ← fields t
  return (.literal d,t)

def property (name : String) (proxy : Bool) (binding := false) : Reader Action := fun t => do
  let (k,t) ← quoted (← take [.word "verifyProperty",.lp,.word name,.comma] t)
  let (d,t) ← expected binding (← take [.comma] t)
  return (.verify proxy k d,← take [.rp,.semi] t)

def member (name : String) : Reader Action := fun t => do
  let (k,t) ← field (← take [.word name] (← same t))
  let (v,t) ← literal (← take [.comma] t)
  return (.read k v,← endCheck t)

def head (name : String) : Reader Key := fun t => do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word name,.comma] t
  let (k,t) ← quoted t
  return (k,← take [.comma,.lc] t)

def accessor (name : String) : Reader Action := fun t => do
  let (k,t) ← head name t
  let (d,t) ← (do
    if let some t := take [.word "get",.colon,.word "function",.lp,.rp,.lc,.rc] t then
      return (({getter := some (some getterId)} : Fields),t)
    let t ← take [.word "set",.colon,.word "function",.lp,.word "_value",.rp,.lc,.rc] t
    return (({setter := some (some setterId)} : Fields),t))
  return (.define true k d .standard,← take [.rp,.semi] (← endObj t))

def denied (name : String) : Reader Action := fun t => do
  let t ← func (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] t)
  let (.define _ k d _,t) ← object name true t <|> accessor name t | none
  return (.define true k d .throws,← endCheck (← take [.rc] t))

def chain (base method : String) : Reader Entry := fun t => do
  let t ← take [.word base,.comma,.lc,.rc,.rp,.semi] (← newProxy (base ++ "Target") t)
  outerLayer (base ++ "Proxy") (base ++ "Target") method t

end Read
end JsProof.Test262.ProxyInspect
