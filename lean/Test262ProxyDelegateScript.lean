import Test262ProxyDelegateRead

/-!
Class syntax fixes the body on each path and determines whether
the first construction uses the proxy or the bound function directly.
The second always invokes Reflect.construct with an explicit subclass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyDelegate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ClassDefinition (Callable Constructible)

namespace Read
open IteratorZip.Read (same compare endObj endCheck decl natural func nonLine)
open KeyedTable.Read (Reader take word Atom text label)
open IteratorStream.Read (list commaList)
open ProxyForward.Read (newProxy outerLayer)

def subclass (base derived getter : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "class",.word derived,.word "extends",.word base,.lc,.word "get",
    .word getter,.lp,.rp,.lc,.word "return"] t
  take [.word "true",.semi,.rc,.rc] (← nonLine t)

def instanceOf (name ctor : String) (t : Tokens) : Option Tokens := do
  take [.word name,.word "instanceof",.word ctor,.rp,.semi] (← assertion t)

def hasMark (name field : String) (t : Tokens) : Option Tokens := do
  take [.word name,.dot,.word field,.rp,.semi] (← assertion t)

def arrayBrand (name : String) (t : Tokens) : Option Tokens := do
  take [.word "Array",.dot,.word "isArray",.lp,.word name,.rp,.rp,.semi] (← assertion t)

def constructList (name source destination : String) : Reader (List Nat) := fun t => do
  let t ← take [.word "Reflect",.dot,.word "construct",.lp,.word source,.comma] (← decl name t)
  let (xs,t) ← list natural t
  return (xs,← take [.comma,.word destination,.rp,.semi] t)

def arrays : Reader Program := fun t => do
  let (entry,t) ← twoLayers "Array" "ArrayTarget" "ArrayProxy" "construct" t
  let t ← take [.word "new",.word "ArrayProxy",.lp] (← decl "array" t)
  let (xs,t) ← commaList natural .rp 8 t
  guard (xs.length ≥ 2)
  let t ← arrayBrand "array" (← take [.semi] t)
  let (a,t) ← checkArray "array" t
  let t ← subclass "Array" "MyArray" "isMyArray" t
  let (ys,t) ← constructList "myArray" "ArrayProxy" "MyArray" t
  guard ys.isEmpty
  let t ← instanceOf "myArray" "MyArray" (← arrayBrand "myArray" t)
  return (⟨.construct .array xs ys,entry,a⟩,← hasMark "myArray" "isMyArray" t)

def creator : Reader Creator := fun t => do
  let t ← take [.word "class",.word "Foo",.lc,.word "constructor",.lp] t
  if let some t := take [.word "arg",.rp,.lc,.word "this",.dot,.word "arg",.eq,
      .word "arg",.semi,.rc,.rc] t then return (.plain,t)
  let t ← take [.word "a",.comma,.word "b",.rp,.lc,.word "this",.dot,.word "sum",.eq,
    .word "a",.plus,.word "b",.semi,.rc,.rc] t
  let (x,t) ← natural (← take [.word "Foo",.dot,.word "bind",.lp,.word "null",.comma]
    (← decl "FooBound" t))
  return (.bound x,← take [.rp,.semi] t)

def checkedField (name : String) (kind : Creator) : Reader Nat := fun t => do
  let field := match kind with | .bound _ => "sum" | _ => "arg"
  expected (← take [.word name,.dot,.word field] (← same t))

def ordinary : Reader Program := fun t => do
  let (kind,t) ← creator t
  let (base,first) := match kind with
    | .bound _ => ("FooBound","FooBound")
    | _ => ("Foo","FooProxy")
  let (entry,t) ← twoLayers base "FooTarget" "FooProxy" "construct" t
  let (x,t) ← natural (← take [.word "new",.word first,.lp] (← decl "foo" t))
  let t ← instanceOf "foo" "Foo" (← take [.rp,.semi] t)
  let (a,t) ← checkedField "foo" kind t
  let t ← subclass "Foo" "Bar" "isBar" t
  let (ys,t) ← constructList "bar" "FooProxy" "Bar" t
  guard (ys.length = 1)
  let (b,t) ← checkedField "bar" kind (← instanceOf "bar" "Bar" t)
  return (⟨.construct kind [x] ys,entry,[num a,num b]⟩,← hasMark "bar" "isBar" t)
end Read

def parse (t : Tokens) : Option Program := do
  let (p,[]) ← Read.own t <|> Read.bound t <|> Read.generator t <|>
    Read.arrays t <|> Read.ordinary t | none
  return p
end JsProof.Test262.ProxyDelegate
