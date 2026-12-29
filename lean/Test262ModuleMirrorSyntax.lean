import Test262ModuleDeferredEdges
import Test262ModuleSourceBindingRead
import Test262ModuleJSONWorld
import Test262ModuleNamespaceKeys

/-!
A deferred namespace in the pristine realm. Read the expected values
from the assertion arguments. All import declarations use the Module
grammar. The JSON alternative requires the single type attribute.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleMirror
open Values ModuleNamespace

inductive Mode where
  | exotic | tag | json
  deriving Repr, DecidableEq

structure Shape where
  typeName : Datum
  prevent : Datum
  proto : Datum
  change : Datum
  preserve : Datum
  keys : List Key
  name : String
  expected : Descriptor
  absent : String
  deriving Repr

structure Expectation where
  field : String
  value : Datum
  deriving Repr

structure DataChecks where
  typeName : Datum
  first : Expectation
  second : Expectation
  deriving Repr

inductive Probe where
  | exotic (ops : Shape)
  | tag (desc : Descriptor)
  | json (desc : Descriptor) (data : DataChecks)
  deriving Repr

structure Entry where
  request : Modules.Request
  probe : Probe
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleSourceRealm.Read (same ending propertyFlag)
open ModuleLive.Parse (literal)
open ModuleDeferredGraph.Read (edges)

def tag : Reader Descriptor := fun ts => do
  let t ← take ([.word "verifyProperty",.lp,.word "ns",.comma] ++ ModuleSourceRealm.Read.tag ++
                [.comma,.lc,.word "value",.colon]) ts
  let (v,t) ← literal t
  let (w,t) ← propertyFlag "writable" t
  let (e,t) ← propertyFlag "enumerable" t
  let (c,t) ← propertyFlag "configurable" t
  return (⟨.scalar v,w,e,c⟩,← take [.comma,.rc,.rp,.semi] t)

def expected (expr : List Lexeme) : Reader Datum := fun ts => do
  let (d,t) ← literal (← take (same ++ expr ++ [.comma]) ts)
  return (d,← ending t)

def reflect (method : String) : List Lexeme :=
  [.word "Reflect",.dot,.word method,.lp,.word "ns"]

def throws (method : String) (args : List Lexeme) (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩ :: t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp] ts | none
  ending (← take (reflect method ++ args ++ [.rp]) t)

def quoted : Reader String
  | ⟨.str raw,_⟩ :: t => do return (← Modules.Parse.ascii raw,t)
  | _ => none

def keys : Reader (List Key) := fun ts => do
  let t ← take ([.word "assert",.dot,.word "compareArray",.lp] ++ reflect "ownKeys" ++
      [.rp,.comma,.lb]) ts
  let (x,t) ← quoted t
  let (y,t) ← quoted (← take [.comma] t)
  let t ← take ([.comma] ++ ModuleSourceRealm.Read.tag ++ [.rb]) t
  return ([.name x,.name y,.tag],← ending t)

def flag (name : String) : Reader Bool := fun ts => do
  let (.flag b,t) ← expected [.word "desc",.dot,.word name] ts | none
  return (b,t)

def properties (ts : Tokens) : Option (String × Descriptor × String) := do
  let call := reflect "getOwnPropertyDescriptor" ++ [.comma]
  let (x,t) ← quoted (← take ([.word "const",.word "desc",.eq] ++ call) ts)
  let (v,t) ← expected [.word "desc",.dot,.word "value"] (← take [.rp,.semi] t)
  let (w,t) ← flag "writable" t
  let (e,t) ← flag "enumerable" t
  let (c,t) ← flag "configurable" t
  let (y,t) ← quoted (← take (same ++ call) t)
  let [] ← ending (← take [.rp,.comma,.word "undefined"] t) | none
  return (x,⟨.scalar v,w,e,c⟩,y)

def shape (ts : Tokens) : Option Shape := do
  let (typeName,t) ← expected [.word "typeof",.word "ns"] ts
  let t ← ending (← take ([.word "assert",.lp,.bang] ++ reflect "isExtensible" ++ [.rp]) t)
  let (prevent,t) ← expected (reflect "preventExtensions" ++ [.rp]) t
  let (proto,t) ← expected (reflect "getPrototypeOf" ++ [.rp]) t
  let (change,t) ← expected (reflect "setPrototypeOf" ++ [.comma,.lc,.rc,.rp]) t
  let (preserve,t) ← expected (reflect "setPrototypeOf" ++ [.comma,.word "null",.rp]) t
  let t ← throws "apply" [.comma,.word "null",.comma,.lb,.rb] t
  let t ← throws "construct" [.comma,.lb,.rb,.comma,.word "ns"] t
  let (xs,t) ← keys t
  let (x,d,y) ← properties t
  return ⟨typeName,prevent,proto,change,preserve,xs,x,d,y⟩

def defaultRead := [Lexeme.word "ns",.dot,.word "default"]

def field : Reader Expectation := fun ts => do
  let ⟨.word k,_⟩ :: t ← take (same ++ defaultRead ++ [.dot]) ts | none
  let (v,t) ← literal (← take [.comma] t)
  return (⟨k,v⟩,← ending t)

def dataChecks (ts : Tokens) : Option DataChecks := do
  let (k,t) ← expected (.word "typeof" :: defaultRead) ts
  let t ← ending (← take (same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp] ++ defaultRead ++
    [.rp,.comma,.word "Object",.dot,.word "prototype"]) t)
  let (a,t) ← field t
  let (b,[]) ← field t | none
  return ⟨k,a,b⟩

def entry (mode : Mode) (ts : Tokens) : Option Entry := do
  if mode == .json then
    let t ← take [.word "import",.word "defer",.star,.word "as",.word "ns",.word "from"] ts
    let (x,t) ← ModuleJSON.Read.name t
    let t ← ModuleJSON.Read.typed (← take [.word "with"] t)
    let (d,t) ← tag (← take [.semi] t)
    return ⟨⟨x,.json,true⟩,.json d (← dataChecks t)⟩
  let ([.deferred x "ns"],t) ← edges (ts.length+1) ts | none
  let r : Modules.Request := {name := x,deferred := true}
  if mode == .exotic then return ⟨r,.exotic (← shape t)⟩
  let (d,[]) ← tag t | none
  return ⟨r,.tag d⟩

end Read
end JsProof.Test262.ModuleMirror
