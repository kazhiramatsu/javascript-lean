import Test262ProxyUpdateRealm
import Test262ProxyQueryRead

/-!
Only literal strict directives are used. Exclude escapes and keep the
strict equality operator in the trap as a single token. Methods need
both the right receiver and the corresponding form of the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyUpdate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := ProxyForward.Tokens

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '=','='::'='::rest => some (.word "===",3,rest)
  | _,_ => ProxyQuery.atom line c cs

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

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer nullish)

def literal : Reader V := fun t => do
  if let some (n,t) := natural t then return (num n,t)
  if let some (s,t) := text t then return (.primitive (.text s),t)
  if let some (b,t) := IteratorZip.Read.bool t then return (flag b,t)
  return (.primitive .null,← take [.word "null"] t)

def allowed (s : Text) : Bool := ProxyQuery.Read.allowed s ||
  ["22","prototype","global"].any (fun n => decide (s = ascii n))

def quoted : Reader Key := fun t => do
  let (s,t) ← text t
  guard (allowed s)
  return (.string s,t)

def field : Reader Key := fun t => do
  if let some t := take [.dot] t then
    let (k,t) ← word t
    guard (allowed (ascii k))
    return (key k,t)
  let t ← take [.lb] t
  if let some (n,t) := natural t then return (indexKey n,← take [.rb] t)
  let (k,t) ← quoted t
  return (k,← take [.rb] t)

def assign (name : String) (base : Origin) (want : Observation) : Reader Action := fun t => do
  let (k,t) ← field (← take [.word name] t)
  let (v,t) ← literal (← take [.eq] t)
  return (.assign base k v want,← take [.semi] t)

def rejected (name : String) : Reader Action := fun t => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma] t
  let t ← take [.str (ascii "use strict"),.semi] (← func t)
  let (op,t) ← assign name .direct .strictError t
  return (op,← endCheck (← take [.rc] t))

def reflected (name : String) : Reader Action := fun t => do
  let t ← take [.word "assert",.lp] t
  let notOk := take [.bang] t
  let t ← take [.word "Reflect",.dot,.word "set",.lp] (notOk.getD t)
  let direct := take [.word name] t
  let t ← direct <|> take [.word "Object",.dot,.word "create",.lp,.word name,.rp] t
  let (k,t) ← quoted (← take [.comma] t)
  let (v,t) ← literal (← take [.comma] t)
  let origin := if direct.isSome then Origin.direct else Origin.child
  return (.assign origin k v (.reflect notOk.isNone),← endCheck (← take [.rp] t))

def readTarget (name : String) : Reader Action := fun t => do
  let (k,t) ← field (← take [.word name] (← same t))
  let (v,t) ← literal (← take [.comma] t)
  return (.target k v,← endCheck t)

def calls (name : String) : Reader Action := fun t => do
  guard (name == "proxy")
  let (n,t) ← natural (← take [.word "trapCalls",.comma] (← same t))
  return (.calls n,← endCheck t)

def saved (name : String) : Reader Action := fun t => do
  guard (name == "plainObjectProxy")
  let (v,t) ← literal (← take [.word "barValue",.comma] (← same t))
  return (.saved v,← endCheck t)

def array (name : String) : Reader Action := fun t => do
  guard (name == "array")
  if let some t := compare t then
    return (.empty,← endCheck (← take [.word name,.comma,.lb,.rb] t))
  return (.prevent,← take [.word "Object",.dot,.word "preventExtensions",.lp,.word name,.rp,.semi] t)

def op (name base : String) : Reader Action := fun t =>
  assign name .direct .normal t <|> rejected name t <|> reflected name t <|>
  readTarget base t <|> calls name t <|> saved name t <|> array base t

def actions (item : Reader Action) : Nat → Reader (List Action)
  | 0 => fun _ => none
  | fuel+1 => fun t => do
    if let some (op,t) := item t then
      let (xs,t) ← actions item fuel t
      return (op::xs,t)
    return ([],t)

def sequence (item : Reader Action) : Reader (List Action) := fun t => do
  let (xs,t) ← actions item 12 t
  guard (!xs.isEmpty)
  return (xs,t)

end Read
end JsProof.Test262.ProxyUpdate
