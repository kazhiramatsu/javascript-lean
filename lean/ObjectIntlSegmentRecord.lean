import ObjectIntlSegmentWalk
import ObjectKeys
import ObjectIntlOptions

/-!
CreateSegmentDataObject inserts properties on a fresh extensible object
with OrdinaryObjectCreate(%Object.prototype%). Keep ordinary descriptor
order and read semantics, with no inherited isWordLike on absent entries.
The parent projects the intrinsic chain to the queried fields.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SegmentWalk
open Values (Text)
open Options (field)

def flagValue (b : Bool) := Value.primitive (.flag b)
def inputValue (s : Text) := Value.primitive (.text s)
def indexValue (i : Nat) := Value.primitive (.number (.ofNat i))

def record (e : Entry) : Object :=
  let base : Object := {prototype:=some 0}
  let o := base.put (field "segment") (.fresh (inputValue e.segment))
  let o := o.put (field "index") (.fresh (indexValue e.index))
  let o := o.put (field "input") (.fresh (inputValue e.input))
  match e.isWordLike with
  | none => o
  | some b => o.put (field "isWordLike") (.fresh (flagValue b))

def heap (e : Entry) : Heap Unit := ⟨[{},record e],()⟩

def Reads (call : Calls Unit) (e : Entry) (name : String) (v : Value) :=
  Get call (heap e) 1 (field name) (.object 1) 2 (.normal v,heap e)

structure Recorded (e : Entry) : Prop where
  order : (record e).ownKeys = e.names.map field
  segment : (record e).own (field "segment") = some (.fresh (inputValue e.segment))
  index : (record e).own (field "index") = some (.fresh (indexValue e.index))
  input : (record e).own (field "input") = some (.fresh (inputValue e.input))
  optional : (record e).own (field "isWordLike") =
    e.isWordLike.map (fun b => Descriptor.fresh (flagValue b))
  segmentRead : ∀ call, Reads call e "segment" (inputValue e.segment)
  indexRead : ∀ call, Reads call e "index" (indexValue e.index)
  inputRead : ∀ call, Reads call e "input" (inputValue e.input)
  wordRead : ∀ call, Reads call e "isWordLike" ((e.isWordLike.map flagValue).getD .undef)

theorem recorded (e) : Recorded e := by
  rcases e with ⟨s,i,t,_|b⟩
  all_goals
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
    all_goals intro call; exact get_iff.mpr rfl

end JsProof.Objects.Intl.SegmentWalk
