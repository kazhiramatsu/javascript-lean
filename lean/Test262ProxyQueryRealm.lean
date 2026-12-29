import ObjectProxyQueries
import Test262ProxyForwardRealm
import ObjectStringEntries
import Test262SymbolIdentity

/-!
The intrinsic projection keeps every queried inherited key,
including string and symbol keys. The local symbol is distinct from
all well-known symbols. An ordinary child may inherit from the outer
proxy or from a new, independent proxy over the same target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyQuery
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open Proxies.Forward (Queries)

def matchKey := Key.symbol Symbols.Constant.matching.id
def replaceKey := Key.symbol Symbols.Constant.replace.id
def privateKey := Key.symbol 13
def regExpProto := 13
def matchId := 14
def replaceId := 15
def getterId := 16
def setterId := 17
def stringProto := 18
def lastIndex := key "lastIndex"

theorem uniqueSymbol : ∀ c : Symbols.Constant, privateKey ≠ .symbol c.id := by
  intro c
  cases c <;> decide

def regexPrototype : Object := {prototype := some objectProto,properties := [
  (matchKey,.data (.object matchId) true false true),
  (replaceKey,.data (.object replaceId) true false true),
  (key "ignoreCase",.accessor (some getterId) none false true),
  (key "global",.accessor (some getterId) none false true)]}

def regexp : Object := {prototype := some regExpProto,properties :=
  [(lastIndex,.data (num 0) true false false)]}

def box (s : Text) :=
  StringIndex.material 0 s (StringIndex.base (some stringProto) s)

theorem string_agrees (s : Text) (small : s.length ≤ Arrays.maxLength) (k : Key) :
    (box s).own k = StringIndex.own s (StringIndex.base (some stringProto) s) k :=
  StringIndex.agrees small (StringIndex.base_separate small _) _

inductive Target where
  | number (n : Nat)
  | receiver
  | inheritsArray
  | array (items : List Nat)
  | slots (first foo : Nat)
  | string (v : Text)
  | regex
  | function (arity : Nat)
  | blank
  deriving Lean.ToExpr, Repr

def Target.object : Target → Object
  | .number n => plain.put (key "attr") (.fresh (num n))
  | .receiver => plain.put (key "attr") (.accessor (some getterId) none true true)
  | .inheritsArray => {prototype := some arrayProto}
  | .array items => Forward.listObject arrayProto (items.map num)
  | .slots _ foo => {prototype := some objectProto,properties := [
    (indexKey 0,.accessor (some getterId) none true true),
    (key "foo",.fresh (num foo)),(key "bar",.accessor none (some setterId) true true)]}
  | .string s => box s
  | .regex => regexp
  | .function n => fn functionProto "" n
  | .blank => plain

inductive Trap where
  | switchKey (cases : List (Key × V))
  | includes (names : List Key)
  deriving Lean.ToExpr, Repr

inductive Origin where
  | direct
  | child
  | sibling
  deriving Lean.ToExpr, Repr

inductive Wanted where
  | actual (v : V)
  | self
  deriving Lean.ToExpr, Repr

inductive Query where
  | read (whereFrom : Origin) (k : Key) (wanted : Wanted)
  | has (whereFrom : Origin) (k : Key) (value : Bool)
  | array
  deriving Lean.ToExpr, Repr

structure Section where
  target : Target
  entry : Entry
  queries : List Query
  nested : Bool := true
  trap : Option Trap := none
  deriving Lean.ToExpr, Repr

abbrev Program := List Section

def Trap.method : Trap → Entry
  | .switchKey _ => .trap "get"
  | .includes _ => .trap "has"

def Section.inner (s : Section) :=
  if s.nested then (s.trap.map Trap.method).getD .absent else s.entry

def Section.outer (s : Section) :=
  if s.nested then s.entry else Entry.absent

def Section.exposed (s : Section) := if s.nested then outerId else innerId

abbrev Memory := Heap Unit

def extras : List Object :=
  [regexPrototype,fn functionProto "[Symbol.match]" 1,fn functionProto "[Symbol.replace]" 2,
   fn functionProto "" 0,fn functionProto "" 1,plain]

def realm (s : Section) : Memory :=
  ProxyForward.initial () s.target.object s.inner s.outer plain plain plain extras

def sibling {S : Type} : Forward.Links S := fun h i =>
  if i = outerId then .live targetId outerOwner else links h i

def getAccessor (target : Target) : Calls Unit := fun id self args h =>
  if id = getterId ∧ args = [] then
    match target with
    | .receiver => (.normal self,h)
    | .slots first _ => (.normal (num first),h)
    | _ => (.typeError,h)
  else (.typeError,h)

theorem receiver {self h} :
    getAccessor .receiver getterId self [] h = (.normal self,h) := rfl

end JsProof.Test262.ProxyQuery
