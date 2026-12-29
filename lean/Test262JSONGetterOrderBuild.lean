import Test262JSONGetterOrderEffect
import ObjectDefineProperty

/-! Create the object, then the accessor function and descriptor.
Object.defineProperty converts a real descriptor object. Literal
accessors use DefinePropertyOrThrow with configurable set to true.
All later assignments and deletions use the updated ordinary heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONGetterOrder
open Objects
open Objects.Properties (Hooks Fields defineProperty toDescriptor applyOne Applied)
open Values (Text Number)
open GeneratorMeta (V flag)
open JSONStringRealm (State Facts)
open JSONDirect (Literal)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

inductive Mode where
  | literal
  | define (enumerable : Bool)
  deriving Repr, Lean.ToExpr

def attributes (fn : ObjectId) (e : Bool) : Object :=
  ((Reviver.fresh 0).put Objects.Properties.Field.enumerable.key (.fresh (flag e))).put
    Objects.Properties.Field.getter.key (.fresh (.object fn))

def hooks : Hooks Facts := ⟨JSONReviver.noGetters,JSONStringRealm.callable⟩

def getterFields (fn : ObjectId) : Fields :=
  .full (.accessor (some fn) none true true)

def install (s : State) (i fn : ObjectId) (key : Key) : Mode → Option (Outcome Facts V)
  | .literal => applyOne .object s i key (getterFields fn)
  | .define e =>
    let (attr,h) := s.allocate (attributes fn e)
    defineProperty .object hooks h h.nodes.length (.object i) key (.object attr)

theorem literal_installed {s i fn key t}
    (ok : install s i fn key .literal = some (.normal (.object i),t)) :
    ∃ o u, s.node i = some o ∧ Applied o key (getterFields fn) u ∧
      t.node i = some u ∧ t = s.setNode i u :=
  Objects.Properties.Applies.success (m := .object)
    (Objects.Properties.applyOne_iff.mp ok)

theorem converted {s i fn key e t}
    (ok : install s i fn key (.define e) = some (.normal (.object i),t)) :
    let (attr,h) := s.allocate (attributes fn e)
    ∃ d u o after,
      toDescriptor hooks h h.nodes.length (.object attr) = some (.normal d,u) ∧
      d.valid = true ∧ u.node i = some o ∧ Applied o key d after ∧
      t.node i = some after ∧ t = u.setNode i after :=
  Objects.Properties.successful_definition ok

inductive Edit where
  | write (k : Text) (x : Literal)
  | erase (k : Text)
  deriving Repr, Lean.ToExpr

def edit (i : ObjectId) (s : State) : Edit → Option State
  | .write k x => store s i k x
  | .erase k => do
    let (.normal true,t) ← Deletion.remove s i (.string k) | none
    return t

inductive Edited (i : ObjectId) (s : State) : Edit → State → Prop where
  | wrote : Stored s i k x t → Edited i s (.write k x) t
  | erased : Deletion.Removed s i (.string k) (.normal true,t) → Edited i s (.erase k) t

theorem edited {i s op t} (ok : edit i s op = some t) : Edited i s op t := by
  cases op with
  | write => exact .wrote (stored ok)
  | erase k =>
    rw [edit] at ok
    obtain ⟨⟨answer,u⟩,removed,last⟩ := bind_some_iff.mp ok
    cases answer with
    | normal success =>
      cases success with
      | false => cases last
      | true => cases last;exact .erased (Deletion.remove_iff.mp removed)
    | _ => cases last

def edits (i : ObjectId) (s : State) : List Edit → Option State
  | [] => some s
  | op::xs => do edits i (← edit i s op) xs

inductive Steps (i : ObjectId) : State → List Edit → State → Prop where
  | stop : Steps i s [] s
  | next : Edited i s op t → Steps i t xs u → Steps i s (op::xs) u

theorem steps {i s ops t} (ok : edits i s ops = some t) : Steps i s ops t := by
  induction ops generalizing s with
  | nil => cases ok; exact .stop
  | cons op xs ih =>
    rw [edits] at ok
    obtain ⟨_,changed,ok⟩ := bind_some_iff.mp ok
    exact .next (edited changed) (ih ok)

end JsProof.Test262.JSONGetterOrder
