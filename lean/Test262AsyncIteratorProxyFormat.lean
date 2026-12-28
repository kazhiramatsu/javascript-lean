import Test262AsyncIteratorNamesThen

/-!
Parse the local formatPropertyName function. Its two reachable cases
are a canonical small integer key and the property name length. The
symbol branch, when supplied, must be a complete implementation with
its own returns. It cannot run on those property keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncIteratorObserve (checkArray ArrayContents confirmed orFail fieldLabel logId freshLog)
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn unit)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens

def stringKey := "\u0060\u0024{objectName}.\u0024{propertyKey}\u0060"
def index := "\u0060\u0024{objectName}[\u0024{propertyKey}]\u0060"
def localSymbol := "\u0060\u0024{objectName}[Symbol('\u0024{propertyKey.description}')]\u0060"
def knownSymbol := "\u0060\u0024{objectName}[\u0024{propertyKey.description}]\u0060"
def registered := "\u0060\u0024{objectName}[Symbol.for('\u0024{Symbol.keyFor(propertyKey)}')]\u0060"

def message (op : String) :=
  "\u0060" ++ op ++ " \u0024{formatPropertyName(key, \"A\")}\u0060"

def lexAll := AsyncIteratorNames.Templates.lexAll
  [stringKey,index,localSymbol,knownSymbol,registered,message "set",message "defineProperty"]

namespace Read
open AsyncIteratorMap.Read (adjacent)

def ret (t : Tokens) : Option Tokens := do adjacent (← take [.word "return"] t)
def name := "objectName"
def prop := "propertyKey"
def label := "formatPropertyName"

def returned (tmpl : String) (t : Tokens) : Option Tokens := do
  take [.word tmpl,.semi,.rc] (← ret t)

def symbols (t : Tokens) : Option Tokens := do
  let t ← take [.word "switch",.lp,.word "typeof",.word prop,.rp,.lc,.word "case",
    .str (ascii "symbol"),.colon,.word "if",.lp,.word "Symbol",.dot,.word "keyFor",
    .lp,.word prop,.rp,.word "!==",.word "undefined",.rp,.lc] t
  let t ← take [.word "else",.word "if",.lp,.word prop,.dot,.word "description",.dot,
    .word "startsWith",.lp,.str (ascii "Symbol."),.rp,.rp,.lc] (← returned registered t)
  let t ← take [.word "else",.lc] (← returned knownSymbol t)
  let t ← take [.word localSymbol] (← ret t)
  take [.rc,.word "case",.str (ascii "string"),.colon] ((take [.semi] t).getD t)

def format (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word label,.lp,.word prop,.comma,.word name,.eq,
    .str [],.rp,.lc] t
  let dispatch := symbols t
  let t ← take [.word "if",.lp,.word prop,.word "!==",.word "String",.lp,.word "Number",
    .lp,.word prop,.rp,.rp,.rp] (dispatch.getD t)
  let t ← take [.word name,.word "?",.word stringKey,.colon,.word prop,.semi] (← ret t)
  if dispatch.isSome then
    let t ← take [.word "default",.colon] t
    return ← take [.rc] (← returned index t)
  returned index t
end Read
end JsProof.Test262.AsyncIteratorProxy
