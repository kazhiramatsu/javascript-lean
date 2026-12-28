import ObjectBoundRestriction
import Test262BoundInvocationTerms
import ObjectLineage

/-! Surface operations on a bound function with an ordinary empty
target. Queries and descriptor literals remain separate from the
harness expectations. Accessor callbacks are closed and effect-free. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundSurface
open Objects
open Values (Text Datum)
open Objects.BoundProperties (Restricted)

inductive Site where
  | inherited | wrapper
  deriving Lean.ToExpr, Repr

inductive Source where
  | anonymous | alias (name : String) | nullish | omitted
  deriving Lean.ToExpr, Repr

structure Declaration where
  fn : String
  parameters : List String
  source : Source
  early : Option BoundInvocation.Field
  name : String
  fixed : List Datum
  deriving Lean.ToExpr, Repr

inductive Cell where
  | data (v : Datum)
  | getter (v : Datum)
  | setter
  | configurable (b : Bool)
  | enumerable (b : Bool)
  | writable (b : Bool)
  deriving Lean.ToExpr, Repr

inductive Query where
  | constant (d : Datum)
  | saved (x : String)
  | prototype
  | parent
  | linked
  | extensible
  | tag
  | wrapperType
  | field (k : Text)
  | fieldType (k : Text)
  | has (k : Text)
  deriving Lean.ToExpr, Repr

inductive Access where
  | read
  | write (d : Datum)
  | writeObject
  deriving Lean.ToExpr, Repr

inductive Event where
  | assign (site : Site) (k : Text) (d : Datum)
  | define (site : Site) (k : Text) (fields : List Cell)
  | save (x : String) (q : Query)
  | compare (a b : Query)
  | denied (k : Restricted) (op : Access)
  deriving Lean.ToExpr, Repr

structure Program where
  decl : Declaration
  events : List Event
  deriving Lean.ToExpr, Repr

abbrev V := Objects.Value

inductive Method where
  | poison | getter (d : Datum) | setter | ordinary
  deriving Repr

structure Extra where
  methods : List (ObjectId × Method)
  bindings : List (String × V) := []
  captured : Option BoundForward.Binding := none

abbrev Store := Heap Extra

def root : ObjectId := 0
def parent : ObjectId := 1
def thrower : ObjectId := 2
def target : ObjectId := 3
def holder : ObjectId := 4
def wrapper : ObjectId := 5

def Site.id : Site → ObjectId
  | .inherited => parent
  | .wrapper => BoundSurface.wrapper

def Source.value : Source → V
  | .omitted => .undef
  | .nullish => .primitive .null
  | .anonymous | .alias _ => .object holder

def bound (d : Declaration) : BoundForward.Binding :=
  ⟨target,d.source.value,d.fixed.map BoundInvocation.bindingValue⟩

def fieldsFree (d : Declaration) : Object :=
  BoundProperties.make (some parent) d.parameters.length d.fixed.length (BoundProperties.ascii d.fn)

def start : Store :=
  let t : Object := {prototype := some parent}
  ⟨[{},BoundProperties.intrinsic root thrower,t,t,{prototype := some root}],
    ⟨[(parent,.ordinary),(thrower,.poison),(target,.ordinary)],[],none⟩⟩

def callable (h : Store) (i : ObjectId) := (h.extra.methods.lookup i).isSome

def invoke : Calls Extra := fun id _ _ h =>
  match h.extra.methods.lookup id with
  | some .poison => (.typeError,h)
  | some (.getter v) => (.normal (.primitive v),h)
  | some .setter => (.normal .undef,h)
  | _ => (.throwValue .undef,h)

def hooks : Objects.Properties.Hooks Extra := ⟨invoke,callable⟩

end JsProof.Test262.BoundSurface
