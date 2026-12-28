import ObjectRegExpOverride

/-! An overriding value suppresses the reuse shortcut in call
mode as well as the original-flags branch. Its conversion runs
only after allocation. Every earlier effect remains in the heap
where the new error object is published. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpOverride
open Values (Text)
open RegExpConstructor (Ops raw convert Converted convert_iff protoKey)
open RegExpDispatch (Mode Slots Ran text)
open RegExpSpelling (invalid)
open Outcome (after)
variable {S : Type}

def finish (err : ObjectId) (t : Heap S) := t.allocate (RegExpFault.fault err)

structure Raised (ops : Ops S) (slots : Slots) (err : ObjectId) (m : Mode)
    (h : Heap S) (i : ObjectId) (f : Value) (s codes : Text) (t : Heap S) : Prop where
  overrideFlags : f ≠ Value.undef
  prepared : Ran ops slots m h i f (.normal (.prepare (text s) f),h)
  prototype : Get ops.getter h ops.ctor protoKey (.object ops.ctor) ops.fuel
    (.normal (.object ops.proto),h)
  fresh : h.node (pending ops h).1 = none
  allocated : (pending ops h).2.node (pending ops h).1 = some (raw ops.proto)
  pattern : Converted ops (pending ops h).2 (text s) (.normal s,(pending ops h).2)
  flags : Converted ops (pending ops h).2 f (.normal codes,t)
  reason : Malformed codes
  distinct : t.node (finish err t).1 = none
  error : (finish err t).2.node (finish err t).1 = some (RegExpFault.fault err)
  preserves : ∀ k o, t.node k = some o → (finish err t).2.node k = some o
  thrown : run ops slots err m h i f =
    some (.throwValue (.object (finish err t).1),(finish err t).2)

variable {ops : Ops S} {h t : Heap S} {i err : ObjectId} {f : Value} {m : Mode}
  {slots : Slots} {s codes : Text}

theorem raised
    (explicit : f ≠ Value.undef)
    (chosen : Ran ops slots m h i f (.normal (.prepare (text s) f),h))
    (base : Get ops.getter h ops.ctor protoKey (.object ops.ctor) ops.fuel
      (.normal (.object ops.proto),h))
    (valid : Strings.allowed s = true)
    (flags : convert ops (pending ops h).2 f = some (.normal codes,t))
    (bad : invalid s codes = true) (err : ObjectId) :
    Raised ops slots err m h i f s codes t := by
  have source : convert ops (pending ops h).2 (text s) = some (.normal s,(pending ops h).2) :=
    Strings.MatchCreation.primitive valid ops.strings _
  refine ⟨explicit,chosen,base,h.allocate_fresh _,h.node_allocate _,convert_iff.mp source,
    convert_iff.mp flags,malformed bad,t.allocate_fresh _,t.node_allocate _,
    fun _ _ old => Heap.allocate_preserves old _,?_⟩
  rw [run,RegExpDispatch.run_iff.mpr chosen]
  change resume ops err (.prepare (text s) f) h = _
  rw [resume,get_iff.mp base]
  change enter ops err (text s) f (.object ops.proto) h = _
  rw [enter,ite_eq_left rfl,source]
  change after (convert ops (pending ops h).2 f) _ = _
  rw [flags]
  change RegExpSyntaxError.validate invalid err s codes t = _
  rw [RegExpSyntaxError.validate,ite_eq_left bad]
  rfl

theorem Raised.stops (yes : Raised ops slots err m h i f s codes t)
    (k : Value → Heap S → Option (Outcome S A)) :
    after (run ops slots err m h i f) k =
      some (.throwValue (.object (finish err t).1),(finish err t).2) := by
  rw [yes.thrown]
  rfl

end JsProof.Objects.RegExpOverride
