import Test262RegExpMark
import Test262RegExpCopy
import ObjectRegExpReuse

/-! The plain literal has an ordinary own constructor data field.
The regular expression case has an internal matcher, original source
and original flags. Assignment to a public property does not forge
or remove those internal slots. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpRelation
open Objects
open Values (Text)
open StringScripts (State World proto)
open StringFlags (Realm Scope original)
open RegExpModifier (Source Entered entered createRx initial ctorName)
open SpeciesConstructor (ctorKey)
open StringMatchIterator (ctor)

inductive Form where
  | plain
  | branded (s : Source)
  deriving Repr, Lean.ToExpr

def Form.code : Form → Option Text
  | .plain => none
  | .branded s => some s.x.code

def Form.ops (scope : Scope) (i : ObjectId) : Form → RegExpConstructor.Ops State
  | .plain => RegExpMatch.nativeOps scope i none
  | .branded s => RegExpCopy.operations scope i s.x.pattern

def Branded (f : Form) (i : ObjectId) (r : Realm) := original r.scope i = f.code

def empty := initial.heap.allocate (proto 0)
def data := Descriptor.fresh (.object ctor)
def value := (proto 0).put ctorKey data
def plain : Realm := ⟨empty.2.setNode empty.1 value,{}⟩

structure Created : Prop where
  fresh : initial.heap.node empty.1 = none
  emptyReceiver : empty.2.node empty.1 = some (proto 0)
  getter : ctorName.Read empty.2
  first : (proto 0).own ctorKey = none
  receiver : plain.heap.node empty.1 = some value
  property : value.own ctorKey = some data
  noMatcher : (Form.plain.ops plain.scope empty.1).original empty.1 = none

theorem created : Created := by
  refine ⟨initial.heap.allocate_fresh (proto 0),initial.heap.node_allocate (proto 0),
    get_iff.mpr rfl,rfl,?_,Object.own_put ..,rfl⟩
  exact Heap.node_setNode (initial.heap.node_allocate (proto 0)) _

def begin : Form → Option (ObjectId × Realm)
  | .plain => some (empty.1,plain)
  | .branded s => do
    let (_,i,r) ← createRx initial s
    return (i,r)

inductive Began : Form → ObjectId → Realm → Prop where
  | plain : Created → Began .plain empty.1 plain
  | branded : Entered initial s p i r → Began (.branded s) i r

theorem began (ok : begin f = some (i,r)) : Began f i r ∧ Branded f i r := by
  cases f with
  | plain => cases ok;exact ⟨.plain created,rfl⟩
  | branded s =>
    obtain ⟨⟨p,j,t⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact ⟨.branded (entered hit),RegExpCopy.code (entered hit)⟩

end JsProof.Test262.RegExpRelation
