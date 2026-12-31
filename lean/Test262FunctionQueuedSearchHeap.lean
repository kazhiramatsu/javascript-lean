import Test262FunctionHeritageRead
import Test262FunctionReturnFrame
import ObjectArrayCreate
import ObjectStringSegment

/-! An ordinary empty array and prototype chain with a non-enumerable inherited push. Function objects are projected to the slots read by the callback path. The globalId later binding is modeled by its writable Script data cell. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionQueuedSearch
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open FunctionHeritage (take tight startOf assertion Picked Written project put)

def boxed (q : Text) := Value.primitive (.text q)
def data (k : String) (v : V) := (key k,Descriptor.fresh v)
def plain (fields : List (Key × Descriptor)) : Object :=
  {prototype := some 0, properties := fields}
def fn : Object := {prototype := some 2}
def empty := Arrays.build (some 1) 0 []

abbrev timer := 4
abbrev prototypeId := 6
abbrev queue := 8
abbrev ac := 9
abbrev globalId := 11
abbrev tags := 12
abbrev searchFn := 13

def initialTimer : Object :=
  {prototype := some 2,properties := [(key "prototype",.data (.object 5) true false false)]}
def starting : Store :=
  ⟨[{},plain [(key "push",FunctionSurface.intrinsic 3)],plain [],fn,
    initialTimer,plain [(key "constructor",FunctionSurface.intrinsic timer)],
    plain [data "initWithCallback" (.object 7)],fn,empty,
    plain [data "startSearch" (.object 10)],fn,
    plain [(key "later",.data .undef true true false)],empty,fn],()⟩

def withProto := initialTimer.put (key "prototype") (.data (.object prototypeId) true false false)
def replacement := starting.setNode timer withProto
def ready := replacement.setNode timer (withProto.put (key "q") (.fresh (.object queue)))

def laterCell (id : ObjectId) := plain [(key "later",.data (.object id) true true false)]

def event (expose : Bool) (query : Text) (method : ObjectId) : Object :=
  let tail := [data "onSearchResult" (.object method)]
  plain (if expose then data "query" (boxed query) :: tail else tail)

def posted (h : Store) (expose : Bool) (q : Text) :=
  let i := h.nodes.length
  let (_,t) := h.allocate (event expose q (i+1))
  let (_,u) := t.allocate fn
  u.setNode globalId (laterCell i)

end JsProof.Test262.FunctionQueuedSearch
