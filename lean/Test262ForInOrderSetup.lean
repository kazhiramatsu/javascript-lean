import ObjectForInAddition
import ObjectDefineOwn
import ObjectPrototype
import ObjectArrayCreate
import Test262PropertyHelper
import Test262ObjectValues
import Test262AsyncFromSyncSyntax

/-!
The projection uses slots 0 and 1 for the target and the optional
prototype. Slot 2 is a pristine Object.prototype with no relevant
own fields. A named property of the array follows OrdinaryDefineOwnProperty.
The grammar has no length or indexed writes on the array. The array
prototype projection keeps the nonenumerable length shadowed by the
target's own length. Getter identities 3 and 4 remain distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInOrder
open GeneratorMeta (ascii key num flag str Store)
open JsProof.Values (Text)
open JsProof.Objects.Properties (Fields)

inductive Label where
  | target | object | array
  deriving DecidableEq, Lean.ToExpr

def Label.variable : Label → String
  | .target => "o"
  | .object => "obj"
  | .array => "arr"

def Label.output : Label → String
  | .target => "keys"
  | .object => "objKeys"
  | .array => "arrKeys"

def Label.current : Label → String
  | .target => "key"
  | .object => "objKey"
  | .array => "arrKey"

inductive Change where
  | put (k : Text) (value : Objects.Value)
  | remove (k : Text)
  | define (k : Text) (fields : Fields)
  | attach
  deriving DecidableEq, Lean.ToExpr

abbrev Entries := List (Text × Objects.Value)

structure Plan where
  label : Label := .target
  own : Entries := []
  proto : Entries := []
  inherit : Bool := false
  changes : List Change := []
  late : Option (Text × Text × Objects.Value) := none
  deriving DecidableEq, Lean.ToExpr

def literal (o : Objects.Object) : Entries → Objects.Object
  | [] => o
  | (x,v)::es => literal (o.put (.string x) (.fresh v)) es

def initial (p : Plan) : Store :=
  let parent := if p.inherit then 1 else 2
  let holder := if p.label = .array then Objects.Arrays.build (some 1) 0 []
    else literal {prototype := some parent} p.own
  let proto := if p.label = .array then Objects.Arrays.build (some 2) 0 []
    else literal {prototype := some 2} p.proto
  ⟨[holder,proto,{},{},{}],()⟩

def inert : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)

def write (h : Store) (k : Text) (v : Objects.Value) : Option Store := do
  let (.normal _,t) ← Objects.strictSet inert h 0 (.string k) v (.object 0) 3 | none
  pure t

def change (h : Store) : Change → Option Store
  | .put k v => write h k v
  | .remove k => do
    let (.normal true,t) ← Properties.delete h 0 (.string k) | none
    pure t
  | .define k fields => do
    let o ← h.node 0
    let t ← Objects.Properties.define o (.string k) fields
    pure (h.setNode 0 t)
  | .attach => do
    let (.normal true,t) ← Objects.Prototypes.set h 0 (some 1) | none
    pure t

def applyAll (h : Store) : List Change → Option Store
  | [] => some h
  | op::ops => do applyAll (← change h op) ops

def setup (p : Plan) := applyAll (initial p) p.changes

def act (p : Plan) : Objects.ForIn.Body Unit :=
  match p.late with
  | none => Objects.ForIn.still
  | some (whenAdded,k,v) => fun name h =>
    if name = whenAdded then write h k v else some h

def evaluate (p : Plan) : Option (Objects.ForIn.Output Unit) := do
  let h ← setup p
  Objects.ForIn.run (act p) (Objects.ForIn.budget h) h (Objects.ForIn.start 0)

end JsProof.Test262.ForInOrder
