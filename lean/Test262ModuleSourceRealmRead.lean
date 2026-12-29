import Test262ModuleSourceSlots
import Test262ModuleAsyncLex
import Test262ModuleSource

/-!
Strict Module grammar for a host-provided intrinsic. The reader retains
the expected values and descriptor flags. Optional messages are string
literals, and the two local aliases must be read under their bound names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceRealm
open Objects Values
open GeneratorMeta (V str key num ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)

inductive Query where
  | data (field : Field) (expected : Descriptor)
  | parent (receiver target : ObjectId)
  | construct (expected : String)
  | accessor (getterType : Text)
  deriving Repr

structure Program where
  ctorType : Text
  query : Query
  deriving Repr

def Query.helper : Query → Bool
  | .data .. | .accessor .. => true
  | _ => false

namespace Read
def intrinsic : List Lexeme := [.word "$262",.dot,.word "AbstractModuleSource"]
def prototype := intrinsic ++ [.dot,.word "prototype"]
def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def parent : List Lexeme := [.word "Object",.dot,.word "getPrototypeOf",.lp]
def tag : List Lexeme := [.word "Symbol",.dot,.word "toStringTag"]

def ending : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: t => take [.rp,.semi] t
  | t => take [.rp,.semi] t

def owner (ts : Tokens) : Option (ObjectId × Tokens) := do
  let t ← take intrinsic ts
  if let some u := take [.dot,.word "prototype"] t then return (abstractProto,u)
  else return (abstractCtor,t)

def expected : Reader V
  | ⟨.number n,_⟩ :: t => some (num n,t)
  | ⟨.str s,_⟩ :: t => some (.primitive (.text s),t)
  | t => do
    let (i,u) ← owner t
    return (.object i,u)

def field (target : ObjectId) (text : Text) : Option Field := do
  let s ← Modules.Parse.ascii text
  if target == abstractCtor then
    match s with
    | "length" => return .length
    | "name" => return .name
    | "prototype" => return .prototype
    | _ => none
  else
    guard (target == abstractProto && s == "constructor")
    return .constructor

def propertyFlag (k : String) (ts : Tokens) : Option (Bool × Tokens) := do
  match ← take [.comma,.word k,.colon] ts with
  | ⟨.word "true",_⟩ :: t => return (true,t)
  | ⟨.word "false",_⟩ :: t => return (false,t)
  | _ => none

def data (target : ObjectId) (s : Text) (ts : Tokens) : Option Query := do
  let k ← field target s
  let (v,t) ← expected (← take [.comma,.lc,.word "value",.colon] ts)
  let (w,t) ← propertyFlag "writable" t
  let (e,t) ← propertyFlag "enumerable" t
  let (c,t) ← propertyFlag "configurable" t
  let [] ← take [.rc,.rp,.semi] t | none
  return .data k (.data v w e c)

def accessor (ts : Tokens) : Option Query := do
  let t ← take (tag ++ [.comma,.lc,.word "enumerable",.colon,.word "false",.comma,
    .word "configurable",.colon,.word "true",.comma,.word "set",.colon,.word "undefined",
    .comma,.word "value",.colon,.word "undefined",.comma,.rc,.comma,.lc,.word "restore",
    .colon,.word "true",.comma,.rc,.rp,.semi]) ts
  let t ← take ([.word "const",.word "ToStringTag",.eq,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp] ++ prototype ++ [.comma] ++ tag ++
    [.rp,.dot,.word "get",.semi]) t
  let ⟨.str ty,_⟩ :: rest ← take (same ++ [.word "typeof",.word "ToStringTag",.comma]) t | none
  let beginCall := same ++ [.word "ToStringTag",.dot,.word "call",.lp]
  let finishCall : List Lexeme := [.rp,.comma,.word "undefined",.rp,.semi]
  let t ← take (beginCall ++ [.number 262] ++ finishCall) (← ending rest)
  let [] ← take (beginCall ++ prototype ++ finishCall) t | none
  return .accessor ty

def verify (ts : Tokens) : Option Query := do
  let (receiver,t) ← owner (← take [.lp] ts)
  let t ← take [.comma] t
  match t with
  | ⟨.str k,_⟩ :: rest => data receiver k rest
  | _ => do guard (receiver == abstractProto); accessor t

def assertion (ts : Tokens) : Option Query := do
  let ⟨.word name,_⟩ :: t ← take [.word "assert",.dot] ts | none
  match name with
  | "throws" =>
    let ⟨.word error,_⟩ :: t ← take [.lp] t | none
    let t ← take ([.comma,.word "function",.lp,.rp,.lc,.word "new"] ++ intrinsic ++ [.lp,.rp,.semi,.rc]) t
    let [] ← ending t | none
    return .construct error
  | "sameValue" =>
    let (receiver,t) ← owner (← take (.lp :: parent) t)
    let ⟨.word expected,_⟩ :: t ← take [.rp,.comma] t | none
    let [] ← ending (← take [.dot,.word "prototype"] t) | none
    match expected with
    | "Function" => return .parent receiver functionProto
    | "Object" => return .parent receiver objectProto
    | _ => none
  | _ => none

def query : Tokens → Option Query
  | ⟨.word "verifyProperty",_⟩ :: t => verify t
  | ⟨.word "var",_⟩ :: t => do
    let (receiver,t) ← owner (← take ([.word "proto",.eq] ++ parent) t)
    let [] ← ending (← take ([.rp,.semi] ++ same ++ [.word "proto",.comma,
      .word "Object",.dot,.word "prototype"]) t) | none
    return .parent receiver objectProto
  | t => assertion t

def parse (ts : Tokens) : Option Program := do
  let ⟨.str expect,_⟩ :: t ← take (same ++ [.word "typeof"] ++ intrinsic ++ [.comma]) ts | none
  return ⟨expect,← query (← ending t)⟩

end Read
end JsProof.Test262.ModuleSourceRealm
