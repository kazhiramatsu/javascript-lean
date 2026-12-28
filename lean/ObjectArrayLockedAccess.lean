import ObjectArrayLocked
import ObjectAssignmentProperty

/-!
A clean ordinary prototype chain with no indexed properties. The
array write, ordinary [[Set]] and strict or non-strict assignment all
use the same receiver. The assignment takes an already converted
canonical index key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.Locked
open Values

open Assign (indexKey lengthKey)
open Integrity (close)

def realm {S : Type} (s : S) (o : Object) : Heap S :=
  ⟨[{},build (some 0) 0 [],o,{},{}],s⟩

def actions {S : Type} (hooks : Compound.Property.Hooks S) (strict : Bool)
    (i : Nat) (v : Value) :=
  Assignment.Property.actions hooks strict
    (fun h => some (.normal (.object 2),h))
    (fun h => some (.normal (.primitive (.text ((Nat.toDigits 10 i).map Char.toNat))),h))
    (fun h => some (.normal v,h))

def result (strict : Bool) (v : Value) : Completion Value :=
  if strict then .typeError else .normal v

structure Ready (o : Object) (n : Nat) : Prop where
  chain : o.prototype = some 1
  size : o.own lengthKey = some (lengthDesc n true)
  outside : Outside o n

variable {S : Type} {o : Object} {n i : Nat}

theorem prevented (s : S) (o : Object) :
    Integrity.ordinary.prevent (realm s o) 2 = some (.normal true,realm s (close o)) := rfl

theorem Ready.get_length (ready : Ready o n) (call : Calls S) (s : S) :
    let h := realm s (close o)
    Get call h 2 lengthKey (.object 2) h.nodes.length
      (.normal (.primitive (.number (.ofNat n))),h) :=
  ⟨_,.own (o:=close o) rfl ready.size,.data⟩

theorem Ready.misses (ready : Ready o n) (later : n ≤ i) (idx : i < maxLength) (s : S) :
    let h := realm s (close o)
    Search h 2 (indexKey i) h.nodes.length none := by
  have no : (build (some 0) 0 []).own (indexKey i) = none :=
    Outside.build _ (Nat.le_refl 0) (Nat.zero_le _) i (Nat.zero_le _) idx
  exact .parent (o:=close o) rfl (ready.outside i later idx) ready.chain
    (.parent (o:=build (some 0) 0 []) rfl no rfl (.missing (o:={}) rfl rfl rfl))

theorem Ready.failed (ready : Ready o n) (later : n ≤ i) (idx : i < maxLength)
    (call : Calls S) (s : S) (v : Value) :
    let h := realm s (close o)
    Set call h 2 (indexKey i) v (.object 2) h.nodes.length (.normal false,h) :=
  ⟨_,ready.misses later idx s,.absent (.closed (o:=close o) rfl (ready.outside i later idx) rfl)⟩

theorem Ready.assigned (ready : Ready o n) (later : n ≤ i) (idx : i < maxLength)
    (hooks : Compound.Property.Hooks S) (s : S) (strict : Bool) (v : Value) :
    let h := realm s (close o)
    Assignment.Executes (actions hooks strict i v) h (result strict v,h) := by
  let h := realm s (close o)
  have refused : Assignment.Property.Written hooks strict h
      (.object 2,.primitive (.text ((Nat.toDigits 10 i).map Char.toNat))) v
      (Compound.setResult strict (.normal false,h)) :=
    .normal rfl (.normal rfl ⟨_,ready.failed later idx hooks.calls s v,rfl⟩)
  cases strict with
  | false => exact Assignment.Property.success.mpr ⟨_,_,_,_,_,rfl,rfl,rfl,refused⟩
  | true =>
    apply Assignment.run_iff.mp
    exact Assignment.write_failed rfl rfl (Assignment.Property.write_iff.mpr refused)

end JsProof.Objects.Arrays.Locked
