import Test262EntryFailureTerms

/-! A fresh realm reserves only the observed intrinsic and closure
identities. Iterator, result, entry, key and error objects allocate
during their respective calls. Constructor checks use ordinary Get. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryFailure
open Objects
open Assignment.Closing (returnKey)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (indexKey)
open Assignments (ascii)

def root := 0
def custom := 1
def customProto := 2
def testError := 3
def testProto := 4
def makeIterator := 5
def nextCall := 6
def closeCall := 7
def doneGet := 8
def valueGet := 9
def firstGet := 10
def secondGet := 11
def stringCall := 12
def apiId := 13
def objectId := 14
def sourceId := 15
def iteratorSymbol := 0

def apiKey := Key.string (ascii "fromEntries")
def constructorKey := Key.string (ascii "constructor")

def empty : Object := {prototype := some root}
def proto (id : ObjectId) := empty.put constructorKey (.data (.object id) true false true)

def apiObject := empty.put apiKey (.data (.object apiId) true false true)
def source := empty.put (.symbol iteratorSymbol) (.fresh (.object makeIterator))

def start : Store :=
  ⟨[{},empty,proto custom,empty,proto testError,
    empty,empty,empty,empty,empty,empty,empty,empty,empty,apiObject,source],{}⟩

theorem distinct :
    start.node sourceId = some source ∧ start.node objectId = some apiObject ∧
    start.node customProto = some (proto custom) ∧ start.node testProto = some (proto testError) ∧
    custom ≠ testError ∧ sourceId < start.nodes.length := ⟨rfl,rfl,rfl,rfl,by decide,by decide⟩

def callable (_ : Store) (f : ObjectId) :=
  f == custom || f == testError || (makeIterator ≤ f && f ≤ objectId)

def methodType (h : Store) : Option Values.Text := do
  let api ← h.node objectId
  let .data (.object fn) .. ← api.own apiKey | none
  return ascii (if callable h fn then "function" else "object")

theorem api_type : methodType start = some (ascii "function") := rfl

def allocate (h : Store) (o : Object) : Reply :=
  (.normal (.object h.nodes.length),(h.allocate o).2)

def raise (h : Store) (parent : ObjectId) : Reply :=
  (.throwValue (.object h.nodes.length),(h.allocate {prototype := some parent}).2)

def make (h : Store) (next : Next) : Reply :=
  let method := match next with
    | .nullish => Objects.Value.primitive .null
    | _ => .object nextCall
  allocate h ((empty.put nextKey (.fresh method)).put returnKey (.fresh (.object closeCall)))

def result (h : Store) (v : Objects.Value) :=
  allocate h ((empty.put doneKey (.fresh (.primitive (.flag false)))).put valueKey (.fresh v))

def accessor (f : ObjectId) := Descriptor.accessor (some f) none true true

def entry (h : Store) : Entry → Reply
  | .primitive v => result h v.value
  | .firstThrows =>
    let (i,t) := h.allocate (empty.put (indexKey 0) (accessor firstGet))
    result t (.object i)
  | .secondThrows _ =>
    let pair := (empty.put (indexKey 0) (accessor firstGet)).put (indexKey 1) (accessor secondGet)
    let (i,t) := h.allocate pair
    result t (.object i)
  | .convertThrows =>
    let (key,t) := h.allocate (empty.put Conversion.toStringKey (.fresh (.object stringCall)))
    let (i,u) := t.allocate (empty.put (indexKey 0) (.fresh (.object key)))
    result u (.object i)

theorem new_error (h : Store) (parent : ObjectId) :
    ∃ i t, raise h parent = (.throwValue (.object i),t) ∧
    h.node i = none ∧ t.node i = some {prototype := some parent} :=
  ⟨_,_,rfl,h.allocate_fresh {prototype := some parent},h.node_allocate _⟩

end JsProof.Test262.EntryFailure
