import Test262FunctionHeritageBridge

/-! Ordinary functions carry writable prototype slots pointing at fresh objects. The arguments array is a separate object. Only the attributes and methods read on these paths are present. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionHeritage
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

abbrev root : ObjectId := 0
abbrev functionProto : ObjectId := 1
abbrev method : ObjectId := 2
abbrev baseFn : ObjectId := 3
abbrev subFn : ObjectId := 5
abbrev container : ObjectId := 7
abbrev arrayProto : ObjectId := 9

def instanceProto (ctor : ObjectId) : Object :=
  {prototype := some root, properties := [(key "constructor",FunctionSurface.intrinsic ctor)]}

def constructorObject (p : ObjectId) : Object :=
  {prototype := some functionProto,
   properties := [(key "prototype",.data (.object p) true false false)]}

def start : Store :=
  ⟨[{}, {prototype := some root, properties := [(tag,.data (.object method) false false false)]},
    {prototype := some functionProto},
    constructorObject 4,instanceProto baseFn,
    constructorObject 6,instanceProto subFn,
    {prototype := some root,properties := [(key "widget",.data (.object 8) true true true)]},
    {prototype := some root},{prototype := some root}],()⟩

def callable (i : ObjectId) := decide (i = functionProto) || decide (i = method) ||
  decide (i = baseFn) || decide (i = subFn)

def ops := hooks method (ordinary callable)

inductive Which where
  | base | child
  deriving Lean.ToExpr

def Which.title : Which → String
  | .base => "DataSource"
  | .child => "DS_JSArray"

def Which.id : Which → ObjectId
  | .base => baseFn
  | .child => subFn

def locate (h : Store) (kind : Which) : Option ObjectId := do
  let i ← project h container (key "widget")
  project h i (key kind.title)

def Located (h : Store) (kind : Which) (f : ObjectId) :=
  ∃ i, Picked h container (key "widget") i ∧ Picked h i (key kind.title) f

theorem located {h kind f} (hit : locate h kind = some f) : Located h kind f := by
  obtain ⟨i,a,b⟩ := unpack hit
  exact ⟨i,picked a,picked b⟩

end JsProof.Test262.FunctionHeritage
