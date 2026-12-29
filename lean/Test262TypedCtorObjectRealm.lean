import Test262TypedCtorObjectRead
import Test262TypedFromTruncateRealm
import Test262TypedInputCellsStorage

/-!
The input and the newly allocated view are distinct. A callback
can mutate the original JS array via its closure. It has no path to
the view being initialized. Storage is therefore width-independent
until constructor return. See TypedStaticStore.commit for byte replay.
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

inductive Event where
  | opened
  | length (n : Nat)
  | item (x : Option V)
  | allocated (n : Nat)
  | cut (n : Nat)
  | write (i : Nat) (x : V)
  deriving DecidableEq

structure State where
  cursor : Indexed.Cursor := ⟨none,.value,0⟩
  body : Option (Flow Unit) := none
  place : Option Place := none
  raw : Column := []
  events : List Event := []
  bad : Bool := false

abbrev Memory := Heap State

def emit (h : Memory) (ev : Event) : Memory :=
  {h with extra:={h.extra with events:=ev::h.extra.events}}

def unsupported (h : Memory) : Outcome State V :=
  (.typeError,{h with extra:={h.extra with bad:=true}})

def Source.family (s : Source) := if s.big then Family.big else .numeric

def pair (a b : Nat) :=
  ((ordinary.put lengthKey (.fresh (number 2))).put (indexKey 0)
    (.fresh (number a))).put (indexKey 1) (.fresh (number b))

def holes (n : Nat) (s : Text) : Object :=
  {prototype:=some root,properties:=[
    (indexKey 0,.fresh (.primitive .null)),
    (indexKey 2,.fresh (number n)),
    (indexKey 3,.fresh (.primitive (.text s))),
    (indexKey 4,.fresh (.primitive (.number .nan))),
    (indexKey 5,.fresh (.symbol (TypedStaticGate.symbol+1))),
    (lengthKey,.fresh (number 5))]}

def twoYields (x y : Datum) : Flow Unit :=
  (Flow.yieldValue (.primitive x)).followedBy (Flow.yieldValue (.primitive y))

def parent := ordinary.put (key "constructor") (.data (.object typed) true false true)
def base (arg : Object) (st : State) : Memory :=
  (Heap.mk (TypedInput.world arg).nodes st).setNode customProto parent

def initial : Source → Memory
  | .cut p =>
    let h := TypedFromTruncate.initial p
    ((Heap.mk h.nodes {}).setNode typed TypedInput.ctor).setNode customProto parent
  | .arrayLike a b => base ((pair a b).put iteratorKey (.fresh (.primitive .null))) {}
  | .generator _ x y => base {prototype:=some iter} {body:=some (twoYields x y)}
  | .sparse n s => base (holes n s) {}

theorem null_method (a b : Nat) (call : Calls State) :
    let h := base (pair a b) {}
    Objects.Set call h src iteratorKey (.primitive .null) (.object src) h.nodes.length
      (.normal true,initial (.arrayLike a b)) := by
  exact set_iff.mpr rfl

def assign (p : TypedFromTruncate.Program) (h : Memory) : Option (Outcome State V) := do
  let seed := TypedFromTruncate.initial p
  let (out,t) ← TypedFromTruncate.cut p {seed with nodes:=h.nodes}
  return (out,emit {h with nodes:=t.nodes} (.cut p.truncate))

theorem assigned {p h t r} (ok : assign p h = some (r,t)) (strict : Bool) :
    let seed := TypedFromTruncate.initial p
    ∃ g, Arrays.SetLength.Invoked TypedFromTruncate.setter src
      (.assign strict (number p.truncate)) {seed with nodes:=h.nodes}
      (.normal (number p.truncate),g) ∧ t.nodes = g.nodes ∧ r = .normal (number p.middle) := by
  obtain ⟨⟨_,_⟩,projected,done⟩ := unpack ok
  cases done
  obtain ⟨g,_,invoked,_,eq,value⟩ := TypedFromTruncate.assigned projected
  rw [eq]
  exact ⟨g,invoked strict,rfl,value⟩
end JsProof.Test262.TypedCtorObject
