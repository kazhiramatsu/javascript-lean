import Test262BoundMetadataSyntax

/-! Prototype mutation, descriptor replacement, boxed values and a
throwing getter. The realm projects the fields read by these scripts.
It does not expose a binding for a prototype, a getter or a thrown
object to a user command. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundMetadata
open Objects
open DescriptorScripts (Store V State)
open BoundProperties (lengthKey nameKey prototypeKey ascii)

def root : ObjectId := 0
def functions : ObjectId := 1
def intrinsic : ObjectId := 2
def errorPrototype : ObjectId := 3
def bindKey : Key := .string (ascii "bind")

def start : Store :=
  { extra := {}
    nodes := [{}, { prototype := some root, properties := [
      (bindKey,.data (.object intrinsic) true false true),
      (lengthKey,BoundProperties.length 0), (nameKey,BoundProperties.name [])]},
      {prototype := some functions}, {prototype := some root}] }

def calls : Calls State := fun _ _ _ h =>
  let (i,t) := h.allocate { prototype := some errorPrototype }
  (.throwValue (.object i),t)

def make (h : Store) (name : Values.Text) (arity : Nat) : ObjectId × Store :=
  let (p,t) := h.allocate { prototype := some root, properties := [
    (.string (ascii "constructor"),.data (.object (h.nodes.length+1)) true false true)] }
  t.allocate { prototype := some functions, properties := [
    (lengthKey,BoundProperties.length arity), (nameKey,BoundProperties.name name),
    (prototypeKey,.data (.object p) true false false)] }

def put (h : Store) (declare : Bool) (x : String) (v : V) : Option Store := do
  guard ((DescriptorScripts.lookup h x).isNone == declare)
  return DescriptorScripts.bindName h x v

def resolve (h : Store) (x : String) : Option ObjectId := do
  let .object i ← DescriptorScripts.lookup h x | none
  return i

def fields (h : Store) : SourceValue → Option (Objects.Properties.Fields × Store)
  | .literal x => some ({value := some (.primitive x)},h)
  | .symbol =>
    some ({value := some (.symbol h.extra.symbols)},
      {h with extra := {h.extra with symbols := h.extra.symbols+1}})
  | .box x => do
    let (.normal v,t) ← DescriptorScripts.boxedValue h (.number x) | none
    return ({value := some v},t)
  | .emptyObject =>
    let (i,t) := h.allocate {prototype := some root}
    some ({value := some (.object i)},t)
  | .getter =>
    let (f,t) := make h [] 0
    some ({getter := some (some f)},t)

def change (h : Store) (i : ObjectId) (key : Slot) (v : SourceValue) : Option Store := do
  let (d,t) ← fields h v
  let o ← t.node i
  let u ← Objects.Properties.define o key.key d
  return t.setNode i u

theorem changed {h s : Store} {i : ObjectId} {key : Slot} {v : SourceValue}
    (ok : change h i key v = some s) :
    ∃ d t o u, fields h v = some (d,t) ∧ t.node i = some o ∧
      Objects.Properties.Applied o key.key d u ∧ s = t.setNode i u := by
  obtain ⟨⟨d,t⟩,source,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,found,rest⟩ := Assign.bind_some_iff.mp next
  obtain ⟨u,applied,result⟩ := Assign.bind_some_iff.mp rest
  cases result
  exact ⟨d,t,o,u,source,found,Objects.Properties.define_iff.mp applied,rfl⟩

def before (h : Store) : Command → Option Store
  | .declare x n =>
    let (i,t) := make h (ascii x) n
    put t true x (.object i)
  | .reserve x => put h true x .undef
  | .fresh declare x key value => do
    let (i,t) := make h [] 0
    let u ← change t i key value
    put u declare x (.object i)
  | .change name key value => do change h (← resolve h name) key value
  | .inheritLength name v => do
    let i ← resolve h name
    let (p,t) := h.allocate { prototype := some root, properties := [
      (lengthKey,.fresh (.primitive v))] }
    let (.normal true,u) ← Prototypes.Change.update root t i (some p) | none
    return u
  | .deleteLength name => do
    let i ← resolve h name
    let (.normal true,u) ← Deletion.remove h i lengthKey | none
    return u
  | _ => none

end JsProof.Test262.BoundMetadata
