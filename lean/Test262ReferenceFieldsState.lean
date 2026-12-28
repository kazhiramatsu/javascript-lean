import Test262ReferenceVoidCall
import Test262NumberText
import Test262FunctionNewConstruct
import ObjectLineage
import Test262AnnexPropertyHeap

/-!
Both numeric keys have a proof against the binary64 Number::toString renderer. The ordinary Get and Set relations use the exact base identity as the receiver, including through a prototype lookup. A constructor reads prototype on each allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceFields
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)

abbrev World := Objects.Heap Unit

inductive Digit where
  | five | six
  deriving Lean.ToExpr, DecidableEq

def Digit.n : Digit → Nat
  | .five => 5
  | .six => 6

def Digit.text (d : Digit) : Text := [48 + d.n]

theorem formatted (d : Digit) : NumberText.render (.ofNat d.n) = some d.text :=
  by cases d <;> decide +kernel

inductive Label where
  | direct (name : String)
  | computed (name : Text)
  | index (i : Digit)
  deriving Lean.ToExpr, DecidableEq

def Label.key : Label → Key
  | .direct x => GeneratorMeta.key x
  | .computed t => .string t
  | .index i => .string i.text

theorem index_uses_number (i : Digit) :
    Label.key (.index i) = Label.key (.computed i.text) ∧
    NumberText.spelling (.ofNat i.n) = i.text ∧
    NumericText.toNumber i.text = some (NumberText.canonical (.ofNat i.n)) :=
  ⟨rfl,NumberText.render_iff.mp (formatted i)⟩

def hooks := (context "" false).calls

def get (h : World) (i : ObjectId) (k : Key) : Option (V × World) := do
  let (.normal v,t) ← Objects.get hooks h i k (.object i) h.nodes.length | none
  pure (v,t)

def write (h : World) (i : ObjectId) (k : Key) (v : V) : Option World := do
  let (.normal true,t) ← Objects.set hooks h i k v (.object i) h.nodes.length | none
  pure t

def CheckedGet (h : World) (i : ObjectId) (k : Key) (v : V) (t : World) :=
  Objects.Get hooks h i k (.object i) h.nodes.length (.normal v,t)

def CheckedSet (h : World) (i : ObjectId) (k : Key) (v : V) (t : World) :=
  Objects.Set hooks h i k v (.object i) h.nodes.length (.normal true,t)

theorem get_iff : get h i k = some (v,t) ↔ CheckedGet h i k v t := by
  constructor
  · intro ok
    obtain ⟨⟨exit,s⟩,got,ok⟩ := unpack ok
    cases exit <;> cases ok
    exact Objects.get_iff.mpr got
  · exact fun ok => repack (Objects.get_iff.mp ok) rfl

theorem write_iff : write h i k v = some t ↔ CheckedSet h i k v t := by
  constructor
  · intro ok
    obtain ⟨⟨exit,s⟩,got,ok⟩ := unpack ok
    cases exit with
    | normal b => cases b <;> cases ok; exact Objects.set_iff.mpr got
    | _ => cases ok
  · exact fun ok => repack (Objects.set_iff.mp ok) rfl

theorem index_alias (h i d) :
    get h i (.string (Digit.text d)) = get h i (Label.key (.index d)) ∧
    ∀ v, write h i (.string (Digit.text d)) v = write h i (Label.key (.index d)) v :=
  ⟨rfl,fun _ => rfl⟩

def empty : FunctionNew.Base.Body Unit := fun _ h => some (.normal .undef,h)

def construct (strict : Bool) : Objects.Assignment.Env.Right Unit := fun h _ => do
  let (.object 5,t) ← read "FooObj" strict h | none
  FunctionNew.Base.construct hooks empty 1 5 t.nodes.length t

theorem constructed {strict h v t} (ok : construct strict h none = some (.normal v,t)) :
    ∃ w, read "FooObj" strict h = some (.object 5,w) ∧
      FunctionNew.Base.Constructed hooks empty 1 5 w.nodes.length w (.normal v,t) := by
  unfold construct at ok
  obtain ⟨⟨value,u⟩,got,ok⟩ := unpack ok
  split at ok
  · rename_i equality
    cases equality
    exact ⟨_,got,FunctionNew.Base.construct_iff.mp ok⟩
  · cases ok

end JsProof.Test262.ReferenceFields
