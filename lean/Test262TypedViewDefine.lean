import Test262TypedViewWrite
import ObjectToDescriptor

/-! Indexed DefineOwnProperty on a value-only data descriptor. Invalid
indices reject with no element conversion or mutation. A successful
definition is proved against the existing indexed-write machine for
any surrounding ordinary heap and primitive conversion callbacks. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TypedViewDefine
open Values Objects TypedViewPlan TypedViewWrite
open TypedArrays (Element)
open IteratorResize (Region Image Buffer span extent)
open ForOf.Resize (scalar conversion)
open TypedArrayWrite (defineIndexed orThrow)
open Resizable (Block)
open Objects.Properties (Field Fields toDescriptor)

def data (e : Element) (v : Nat) : Fields := {value := some (.primitive (scalar e v))}

def literal (e : Element) (v : Nat) : Objects.Object :=
  {prototype := some 0,properties := [(Field.value.key,.fresh (.primitive (scalar e v)))]}

def realm (e : Element) (v : Nat) : Heap Unit := ⟨[{},literal e v],()⟩

theorem converted_literal (e : Element) (v : Nat) (hooks : Objects.Properties.Hooks Unit) :
    toDescriptor hooks (realm e v) 2 (.object 1) = some (.normal (data e v),realm e v) := rfl

theorem coerced (e : Element) (v : Nat) :
    TypedArrayWrite.scalar (TypedArrayWrite.isBig e) (scalar e v) =
      some (.normal (scalar e v)) := by
  cases e <;> rfl

structure Applied (x : Slot) (r : Region) (e : Element) (le : Bool)
    (b : Block) (i v : Nat) (success : Bool) (last : Block) : Prop where
  canonical : TypedArrayIndex.Classified (Assign.indexKey i) (.numeric (.ofNat i))
  descriptor : ∀ hooks, toDescriptor hooks (realm e v) 2 (.object 1) =
    some (.normal (data e v),realm e v)
  step : ∀ {S : Type} (hook : TypedArrayWrite.Primitive S) (h : Heap S),
    defineIndexed hook (layout x r e le) (store b h) (Assign.indexKey i) (data e v) =
      some (.normal success,store last h)
  result : orThrow x.index (.normal success) =
    if success then .normal (.object x.index) else .typeError

variable {r : Region} {s : Buffer} {e : Element} {le : Bool}
  {b : Block} {i v : Nat}

theorem refused (x : Slot) (image : Image e le s b) (small : i < 10)
    (absent : ¬ i < count r s) (v : Nat) : Applied x r e le b i v false b := by
  have tag := (TypedSearch.key_proof small).canonical
  refine ⟨tag,converted_literal e v,?_,rfl⟩
  intro S hook h
  exact TypedArrayWrite.define_iff.mpr ⟨_,tag,.invalid (unavailable image small absent x)⟩

theorem defined (x : Slot) (image : Image e le s b) (small : i < 10)
    (live : i < count r s) (bound : v < 21) :
    ∃ c, Applied x r e le b i v true c ∧
      Image e le (IteratorStable.setCell s (r.offset+i) v) c ∧
      (r.offset+i+1)*e.bytes ≤ b.size := by
  have tag := (TypedSearch.key_proof small).canonical
  have valid := available image small live x
  obtain ⟨word,nan,encoded,range,next⟩ := changed image (within live) bound
  refine ⟨_,⟨tag,converted_literal e v,?_,rfl⟩,next,range⟩
  intro S hook h
  apply TypedArrayWrite.define_iff.mpr
  refine ⟨_,tag,.value valid ⟨rfl,rfl,rfl,rfl⟩ rfl ?_⟩
  refine .done (.scalar (d:=scalar e v) (t:=store b h) rfl (coerced e v)) ?_
  have enc : TypedArrayWrite.encode (layout x r e le) (scalar e v) = some (word,nan) := by
    change (TypedArrayResize.format e).encode (TypedArrayIndex.converted e (scalar e v)) = _
    rw [converted]; exact encoded
  have eq : store (extent e s.size (((span e s.size).span le (r.offset+i)).write word b.data)) h =
      TypedArrayWrite.write (layout x r e le) (store b h) i word := by
    rw [← address x r e le b s.size i]
    unfold store extent
    dsimp only
    rw [← image.size]
    rfl
  rw [eq]
  exact .hit valid enc

end JsProof.Test262.TypedViewDefine
