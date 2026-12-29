import Test262TypedCtorObjectRealm

/-!
GetMethod is resolved on the actual source. Generator yield
continuations use normal next(undefined) and terminate with done.
The array branch uses the ordinary indexed iterator, with reads from
the current heap. No storage conversion occurs on the iterator path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Static (End Phase)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open TypedArrayFamily (Factory Family Features Visits)
open TypedArrays.Species (number)
open TypedStaticGate (iteratorKey ordinary)
open TypedStaticGate.Id (typed customProto src iter openIt next root arrayProto)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize)
open ByteConversions (Column atIndex)
open Assign (lengthKey indexKey)
open Iteration
open GeneratorControl (Flow)

open Keyed.Constructor (doneKey valueKey)
open GeneratorControl (Host Request Trace drive drive_sound)

def host : Host Unit Memory := fun _ _ => none
def again : Request := ⟨.next,.undef⟩

theorem yielded (x y : Datum) (h : Memory) :
    ∃ a b, Trace host (twoYields x y) h ⟨.suspended (.primitive x) a,h,[]⟩ ∧
      (∀ u, Trace host (a again) u ⟨.suspended (.primitive y) b,u,[]⟩) ∧
      ∀ t, Trace host (b again) t ⟨.stopped .normal,t,[]⟩ :=
  ⟨_,_,.pause,fun _ => .pause,fun _ => .stop⟩

def answer (h : Memory) (value : Option V) : Outcome State V :=
  let o := (ordinary.put valueKey (.fresh (value.getD .undef))).put doneKey
    (.fresh (flag value.isNone))
  let (i,t) := h.allocate o
  (.normal (.object i),emit t (.item value))

def generator (h : Memory) : Option (Outcome State V) := do
  let body ← h.extra.body
  let result ← drive host body h
  let t := result.state
  match result.outcome with
  | .suspended v k => return answer {t with extra:={t.extra with body:=some (k again)}} (some v)
  | .stopped .normal => return answer {t with extra:={t.extra with body:=none}} none
  | _ => none

def array (h : Memory) : Option (Outcome State V) := do
  let proto : Indexed.Layout := ⟨root,arrayProto⟩
  let (i,t) ← Indexed.next (Indexed.plain proto) ⟨h,h.extra.cursor⟩
  let .primitive (.flag done) ← IteratorPlan.staticRead t.heap i doneKey | none
  let item ← IteratorPlan.staticRead t.heap i valueKey
  let u := {t.heap with extra:={t.heap.extra with cursor:=t.cursor}}
  return (.normal (.object i),emit u (.item (if done then none else some item)))

def attempt (s : Source) (f : ObjectId) (self : V) (args : List V)
    (h : Memory) : Option (Outcome State V) := do
  guard (args = [])
  match s with
  | .cut p =>
    if f = openIt ∧ self = .object src then
      let t := {h with extra:={h.extra with cursor:=⟨some src,.value,0⟩}}
      return (.normal (.object iter),emit t .opened)
    if f = next ∧ self = .object iter then return ← array h
    guard (f = TypedFromTruncate.fn ∧ self = .object TypedFromTruncate.box)
    assign p h
  | .generator .. =>
    guard (self = .object src)
    if f = openIt then return (.normal self,emit h .opened)
    guard (f = next)
    generator h
  | _ => none

def call (s : Source) : Calls State := fun f self args h =>
  (attempt s f self args h).getD (unsupported h)

def callable (_ : Memory) (i : ObjectId) :=
  decide (i = openIt ∨ i = next ∨ i = TypedFromTruncate.fn)

def methods (s : Source) : Conversion.Operations State where
  get h i k := get (call s) h i k (.object i) h.nodes.length
  callable h v := match v with
    | .object i => callable h i
    | _ => false
  call h f self args := match f with
    | .object i => some (call s i self args h)
    | _ => none

def size (s : Source) (h : Memory) (i : Nat) : Option (Outcome State Nat) := do
  let (.normal (.primitive (.number n)),t) ← get (call s) h i lengthKey (.object i) h.nodes.length
    | none
  let count := ArraySearch.toLength (ArraySearch.truncate n)
  return (.normal count,emit t (.length count))
end JsProof.Test262.TypedCtorObject
