import Test262ProxyQueryRealm
import Test262ProxyForwardRead

/-!
The two regular-expression literals are accepted only as distinct
whole tokens in initializer position. No pattern is executed. Limit
ordinary key accesses to the explicitly projected names and numeric
indices so unmodelled inherited properties stay unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyQuery
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := ProxyForward.Tokens

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '/','('::'?'::':'::')'::'/'::'i'::rest => some (.word "/(?:)/i",7,rest)
  | '/','('::'?'::':'::')'::'/'::'m'::rest => some (.word "/(?:)/m",7,rest)
  | '/','('::'?'::':'::')'::'/'::'g'::rest => some (.word "/(?:)/g",7,rest)
  | _,_ => IteratorZip.atom line c cs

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
  if KeyedScan.safeLines cs then
    match scan 0 false [] s.utf8ByteSize cs with
    | some ts => .ok ts
    | none => reject "syntax" "unsupported proxy property token"
  else reject "syntax" "unsupported Unicode line separator"



open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open Proxies.Forward (Queries)

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer nullish)

def observedNames := ["attr","foo","bar","lastIndex","length","name","ignoreCase",
  "0","1","2","4","6","10"]

def allowed (s : Text) := observedNames.any (fun name => decide (ascii name = s))

def operand (symbol : Bool) : Reader Key := fun t => do
  if let some (s,t) := text t then
    guard (allowed s)
    return (.string s,t)
  if let some (n,t) := natural t then return (indexKey n,t)
  if let some t := take [.word "sym"] t then
    guard symbol
    return (privateKey,t)
  if let some t := take [.word "Symbol",.dot,.word "match"] t then return (matchKey,t)
  return (replaceKey,← take [.word "Symbol",.dot,.word "replace"] t)

def memberKey (symbol : Bool) : Reader Key := fun t => do
  if let some t := take [.dot] t then
    let (name,t) ← word t
    guard (observedNames.contains name)
    return (key name,t)
  let (k,t) ← operand symbol (← take [.lb] t)
  return (k,← take [.rb] t)

structure Scope where
  name : String
  symbols : Bool := false
  array : Bool := false
  sibling : Bool := false

def subject (env : Scope) : Reader Origin := fun t => do
  if env.sibling then return (.sibling,← take [.word env.name] t)
  if let some t := take [.word env.name] t then return (.direct,t)
  return (.child,← take [.word "Object",.dot,.word "create",.lp,.word env.name,.rp] t)

def wanted (env : Scope) (whereFrom : Origin) : Reader Wanted := fun t => do
  if let some (n,t) := natural t then return (.actual (num n),t)
  if let some (s,t) := text t then return (.actual (.primitive (.text s)),t)
  if let some t := take [.word "undefined"] t then return (.actual .undef,t)
  if let some t := take [.word env.name] t then
    match whereFrom with
    | .child => none
    | _ => return (.self,t)
  let t ← take [.word "RegExp",.dot,.word "prototype",.lb,
    .word "Symbol",.dot,.word "match",.rb] t
  return (.actual (.object matchId),t)

def assertion := take [.word "assert",.lp]

def containsKey (env : Scope) : Reader (Origin × Key) := fun t => do
  let (k,t) ← operand env.symbols t
  let (origin,t) ← subject env (← take [.word "in"] t)
  return ((origin,k),t)

def has (env : Scope) : Reader Query := fun t => do
  let t ← assertion t
  if let some t := take [.word "Reflect",.dot,.word "has",.lp] t then
    let (origin,t) ← subject env t
    let (k,t) ← operand env.symbols (← take [.comma] t)
    return (.has origin k true,← endCheck (← take [.rp] t))
  if let some t := take [.bang,.lp] t then
    let ((origin,k),t) ← containsKey env t
    return (.has origin k false,← endCheck (← take [.rp] t))
  let ((origin,k),t) ← containsKey env t
  return (.has origin k true,← endCheck t)

def value (env : Scope) : Reader Query := fun t => do
  let t ← same t
  if let some t := take [.lp] t then
    let ((origin,k),t) ← containsKey env t
    let (b,t) ← IteratorZip.Read.bool (← take [.rp,.comma] t)
    return (.has origin k b,← endCheck t)
  let (origin,t) ← subject env t
  let (k,t) ← memberKey env.symbols t
  let (wanted,t) ← wanted env origin (← take [.comma] t)
  return (.read origin k wanted,← endCheck t)

def arrays (env : Scope) : Reader Query := fun t => do
  guard env.array
  let t ← take [.word "arrayProxy",.comma,.word "array"] (← compare t)
  return (.array,← endCheck t)

def queries (env : Scope) : Nat → Reader (List Query)
  | 0 => fun _ => none
  | fuel+1 => fun t => do
    if let some (q,t) := value env t <|> has env t <|> arrays env t then
      let (xs,t) ← queries env fuel t
      return (q::xs,t)
    return ([],t)

def answers (env : Scope) : Reader (List Query) := fun t => do
  let (xs,t) ← queries env 10 t
  guard (!xs.isEmpty)
  return (xs,t)
end Read
end JsProof.Test262.ProxyQuery
