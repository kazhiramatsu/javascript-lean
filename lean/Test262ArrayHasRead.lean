import ObjectPrototypeExotic
import ObjectProxyHasLaws
import ObjectArraySearchPrelude
import Test262ArrayHostRealm
import Test262ArraySizeRealm

/-!
An allowProxyTraps handler supplies has only. The expression
pk in t goes to the target and its ordinary prototype chain. The
offset object clears the receiver only after the length read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (plain literal)
open IteratorCells.Read (binding value declaration)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open ArrayHost (methodName methodRef)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

structure Program where
  input : IteratorCells.Elements
  offset : Number
  method : Method
  needle : Datum
  deriving Repr, Lean.ToExpr

def install : Parts :=
  [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "array",.comma,
   .word "new",.word "Proxy",.lp,.word "Array",.dot,.word "prototype",.comma,
   .word "allowProxyTraps",.lp,.lc,.word "has",.colon,.word "function",
   .lp,.word "t",.comma,.word "pk",.rp,.lc]

def resize : Parts :=
  [.word "pk",.word "in",.word "t",.semi,.rc,.rc,.rp,.rp,.rp,.semi] ++
  binding "fromIndex" ++ [.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc,
    .word "array",.dot,.word "length",.eq,.decimal 0,.semi]

def parse (t : Tokens) : Option Program := do
  let (xs,t) ← declaration "array" t
  guard (!xs.isEmpty)
  let (n,t) ← number (← returned (← take resize (← returned (← take install t))))
  let (m,t) ← ArrayHost.Read.call (← take [.semi,.rc,.rc,.semi] t)
  let (x,t) ← value (← take [.word "array",.comma] t)
  let [] ← take [.comma,.word "fromIndex",.rp,.semi] t | none
  return ⟨xs,n,m,x⟩

abbrev Events := List Key
abbrev Memory := Heap Events
def proxyId : ObjectId := control
def handler : ObjectId := expected
def trap : ObjectId := repeated
def offsetId := 26
def offsetFn := 27
def hasKey := key "has"

def link (_ : Memory) (i : ObjectId) : Link :=
  if i = proxyId then .live arrayProto handler else .ordinary

def prototype :=
  let a := IteratorCells.arrayPrototype.put (key "indexOf")
    (.data (.object (methodRef .indexOf)) true false true)
  a.put (key "lastIndexOf") (.data (.object (methodRef .lastIndexOf)) true false true)

def handlerNode := plain.put hasKey (.fresh (.object trap))

def Program.initial (p : Program) : Memory :=
  ⟨[{},prototype,IteratorCells.arrayConstructor,plain,plain,plain,plain,plain,
    plain,plain,plain,plain,plain,plain,plain,literal p.input,{},handlerNode,
    plain,ArrayHost.freshFn,ArrayHost.freshFn,plain,plain,
    plain.put (key "call") (.data (.object ArrayPrepare.callId) true false true),
    plain,ArrayHost.freshFn],[]⟩

def offsetObject := plain.put Conversion.valueOfKey (.fresh (.object offsetFn))

def Program.setup (p : Program) : Option Memory := do
  let h ← Prototypes.attach link p.initial source proxyId
  return ((h.allocate offsetObject).2.allocate ArrayHost.freshFn).2

def Program.request (p : Program) : Request :=
  ⟨p.method,.object source,.primitive p.needle,some (.object offsetId)⟩

theorem attached (p : Program) :
    let t := Prototypes.replace p.initial source (literal p.input) (some proxyId)
    Prototypes.attach link p.initial source proxyId = some t ∧
    t.node source = some {(literal p.input) with prototype:=some proxyId} ∧
    t.node handler = some (plain.put hasKey (.fresh (.object trap))) ∧
    p.setup = some ((t.allocate offsetObject).2.allocate ArrayHost.freshFn).2 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem separate (p : Program) {h} (ok : p.setup = some h) :
    h.node source = some {(literal p.input) with prototype:=some proxyId} ∧
    h.node offsetId = some offsetObject ∧ h.node offsetFn = some ArrayHost.freshFn ∧
    h.node arrayProto = some prototype ∧
    h.extra = [] := by
  rw [(attached p).2.2.2] at ok
  cases ok;exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end JsProof.Test262.ArrayHas
