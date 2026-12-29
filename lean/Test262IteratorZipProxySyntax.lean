import Test262IteratorZipRowsSyntax
import ObjectProxyDispatch
import Test262SymbolRepresentation

/-!
Proxy observations at helper construction. Distinct script factories
provide the raw target, each exposed proxy, the trap closure and
the cursor over the original Array values. Internal dispatch tags
are never returned as JavaScript observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod)
open Objects.Proxies (Link Report)

structure Labels where
  outer : Text
  first : Text
  second : Text
  third : Text
  deriving Repr, Lean.ToExpr

structure Trial where
  mode : V
  modeTag : Text
  paddingTag : Text
  expected : List Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | inputs (keyed : Bool) (bad : List V) (labels : Labels) (advance : Text) (expected : List Text)
  | options (keysTag : Text) (trials : List Trial)
  deriving Repr, Lean.ToExpr

inductive Style where
  | flat (name : Text)
  | record (name : Text)
  | keys (msg : Text)
  | raw

structure Live where
  proxy : ObjectId
  target : ObjectId
  handler : ObjectId
  style : Style

structure Custom where
  self : ObjectId
  cursor : ObjectId
  start : Option Text
  advance : Text
  close : Option Text

structure State where
  log : List Text := []
  failed : Bool := false
  sites : List Live := []
  cursors : List (ObjectId × Indexed.Cursor) := []
  inner : Option ObjectId := none
  custom : Option Custom := none
  trial : Option (ObjectId × Trial) := none

abbrev Memory := Heap State
abbrev Answer := Outcome State V

def record (h : Memory) (msg : Text) : Memory :=
  {h with extra := {h.extra with log := msg :: h.extra.log}}

def abort {A : Type} (h : Memory) : Outcome State A :=
  (.typeError,{h with extra := {h.extra with failed := true}})

inductive Fn where
  | bridgeSymbol | bridgeNext | bridgeReturn | get | own | keys
  | wrap | bomb | method | advance | leave | mode | padding
  deriving DecidableEq

def functions := [Fn.bridgeSymbol,.bridgeNext,.bridgeReturn,.get,.own,.keys,
  .wrap,.bomb,.method,.advance,.leave,.mode,.padding]

def Fn.id : Fn → ObjectId
  | .bridgeSymbol => 22
  | .bridgeNext => 23
  | .bridgeReturn => 24
  | .get => 25
  | .own => 26
  | .keys => 27
  | .wrap => 28
  | .bomb => 29
  | .method => 30
  | .advance => 31
  | .leave => 32
  | .mode => 33
  | .padding => 34
def Fn.value (f : Fn) : V := .object f.id

def initial : Memory :=
  ⟨IteratorZipRows.initial.nodes ++ List.replicate functions.length routine,{}⟩

theorem new_methods : IteratorZipRows.initial.nodes.length = 22 ∧
    functions.length = 13 ∧ (functions.map Fn.id).Nodup := by decide

def byProxy (h : Memory) (i : ObjectId) : Option Live :=
  h.extra.sites.find? fun x => x.proxy == i

def byHandler (h : Memory) (i : ObjectId) : Option Live :=
  h.extra.sites.find? fun x => x.handler == i

def asKey : Proxies.Method → Option Key
  | .read => some (key "get")
  | .own => some (key "getOwnPropertyDescriptor")
  | .keys => some (key "ownKeys")
  | _ => none

def trap (style : Style) : Proxies.Method → Fn
  | .read => match style with | .keys _ => .bomb | _ => .get
  | .own => match style with | .record _ => .own | _ => .bomb
  | .keys => match style with | .record _ | .keys _ => .keys | _ => .bomb
  | _ => .bomb

def handlerFor (style : Style) : Object :=
  {root with properties := [
    (key "get",.fresh (trap style .read).value),
    (key "getOwnPropertyDescriptor",.fresh (trap style .own).value),
    (key "ownKeys",.fresh (trap style .keys).value)]}

def shadow : Object :=
  {root with properties := [
    (.symbol symbol,.accessor (some Fn.bridgeSymbol.id) none true true),
    (nextKey,.accessor (some Fn.bridgeNext.id) none true true),
    (returnKey,.accessor (some Fn.bridgeReturn.id) none true true)]}

def proxy (h : Memory) (target : ObjectId) (style : Style) : ObjectId × Memory :=
  let (handler,t) := h.allocate (handlerFor style)
  let (id,u) := t.allocate shadow
  let site : Live := ⟨id,target,handler,style⟩
  (id,{u with extra := {u.extra with sites := site :: u.extra.sites}})

end JsProof.Test262.IteratorZipProxy
