import Test262IteratorArrayMeta
import ObjectArrayTrim

/-!
Intrinsic projections for ES2025 Array.prototype, its search and
flattening methods, the species accessor and the unscopables object.
Only the distinct ES2026 instance contains Array.fromAsync. All method
metadata is created independently of the syntax checking the properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)

abbrev Tokens := Lex.Tokens
abbrev Memory := World
def lexAll := IteratorIndexed.lexAll

def globalId := 2
def symbolId := 3
def arrayId := 4
def protoId := 5
def getterId := 6
def listId := 11
def asyncId := 12

def speciesKey := Key.symbol Symbols.Constant.species.id
def scopeKey := Key.symbol Symbols.Constant.unscopables.id
def speciesDesc := Descriptor.accessor (some getterId) none false true

inductive Member where
  | findLast | findLastIndex | flat | flatMap
  deriving Repr, Lean.ToExpr, DecidableEq

def Member.name : Member → String
  | .findLast => "findLast"
  | .findLastIndex => "findLastIndex"
  | .flat => "flat"
  | .flatMap => "flatMap"

def Member.arity : Member → Nat
  | .flat => 0
  | _ => 1

def Member.id : Member → ObjectId
  | .findLast => 7
  | .findLastIndex => 8
  | .flat => 9
  | .flatMap => 10

def members : List Member := [.findLast,.findLastIndex,.flat,.flatMap]

def unscopableNames : List String :=
  ["at","copyWithin","entries","fill","find","findIndex","findLast","findLastIndex",
   "flat","flatMap","includes","keys","toReversed","toSorted","toSpliced","values"]

def scope : Object :=
  {properties := unscopableNames.map fun s => (key s,.fresh (.primitive (.flag true)))}

def slot (name : String) (id : ObjectId) :=
  (key name, Descriptor.data (.object id) true false true)

def global : Object :=
  {prototype:=some 0,properties:=[slot "Array" arrayId,slot "Symbol" symbolId]}

def symbol : Object :=
  GeneratorMeta.fn 1 "Symbol" 0
    [(key "species",.data (.symbol Symbols.Constant.species.id) false false false),
     (key "unscopables",.data (.symbol Symbols.Constant.unscopables.id) false false false)]

def array (modern : Bool) : Object :=
  let extra := if modern then [slot "fromAsync" asyncId] else []
  GeneratorMeta.fn 1 "Array" 1
    ([(key "prototype",.data (.object protoId) false false false),
       (speciesKey,speciesDesc)] ++ extra)

def proto : Object :=
  let a := Arrays.build (some 0) 0 []
  {a with properties:=a.properties ++ (members.map fun m => slot m.name m.id) ++
     [(scopeKey,.data (.object listId) false false true)]}

def world (modern : Bool) (helper : Helpers) : World :=
  let extra := if modern then [GeneratorMeta.fn 1 "fromAsync" 1] else []
  let nodes := [{},{prototype:=some 0},global,symbol,array modern,proto,
    GeneratorMeta.fn 1 "get [Symbol.species]" 0] ++
      (members.map fun m => GeneratorMeta.fn 1 m.name m.arity) ++ [scope] ++ extra
  {helpers:=helper,heap:=⟨nodes,()⟩,slots:=[(globalId,.plain),(symbolId,.builtIn),
    (arrayId,.ctor),(protoId,.plain),(getterId,.builtIn),(listId,.plain),(asyncId,.builtIn)] ++
     members.map fun m => (m.id,.builtIn)}

def start := world false .property

def invoke : Calls Unit := fun i self args h =>
  if i = getterId && args.isEmpty then (.normal self,h) else (.typeError,h)

abbrev Reads (h : World) (i : ObjectId) (k : Key) (v : V) : Prop :=
  Get invoke h.heap i k (.object i) 1 (.normal v,h.heap)

structure Roots (h : World) : Prop where
  arrayGlobal : Reads h globalId (key "Array") (.object arrayId)
  prototype : Reads h arrayId (key "prototype") (.object protoId)
  symbolGlobal : Reads h globalId (key "Symbol") (.object symbolId)
  species : Reads h symbolId (key "species") (.symbol Symbols.Constant.species.id)
  unscopables : Reads h symbolId (key "unscopables") (.symbol Symbols.Constant.unscopables.id)

theorem roots (modern : Bool) (helper : Helpers) : Roots (world modern helper) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem method (m : Member) :
    Reads start protoId (key m.name) (.object m.id) ∧
    (start.role m.id).callable = true ∧
    Reads start m.id (key "name") (str m.name) ∧
    Reads start m.id lengthKey (num m.arity) := by
  cases m <;> exact ⟨get_iff.mpr rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem scope_holder :
    Reads start protoId scopeKey (.object listId) ∧
    start.heap.node listId = some scope ∧ scope.prototype = none ∧ scope.own (key "with") = none :=
  ⟨get_iff.mpr rfl,rfl,rfl,rfl⟩

theorem edition :
    (array false).own (key "fromAsync") = none ∧
    Reads (world true .property) arrayId (key "fromAsync") (.object asyncId) :=
  ⟨rfl,get_iff.mpr rfl⟩
end JsProof.Test262.IteratorMembers
