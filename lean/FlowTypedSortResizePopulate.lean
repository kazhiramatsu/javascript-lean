import FlowTypedSortResizeExecute

/-! A bounded writer for the descending samples. The successful
seeding derivation fixes the number of write operations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortResizeComposition
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Number Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open TypedSortResize
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V} {how : TypedSortResize.Order} {c : Context}
  {xs ys : List Nat} {caught twice : Bool}

open IteratorResizeEdit (Memory memory)
open Flow.Linear (ask ask_iff require_iff)
open Objects.Assign (indexKey)

def populate (e : Element) (twice derived : Bool) : Nat → Nat → Code Memory Unit
  | i,0 => .read fun h => require (i = h.extra.size) (.done ())
  | i,n+1 => .read fun h => require (i < h.extra.size) <|
    ask (descending twice i) fun result =>
    require (result = .ofNat (seed twice i)) <|
    ask (ResizeAccess.convert e derived (seed twice i)) fun x =>
      (ResizeAccess.put full (format e).big owner (indexKey i) x).bind fun
      | .normal () => populate e twice derived (i+1) n
      | _ => .blocked "seed must store"

theorem measured (image : Image e le s b) (view : Trace (width full e) b i b) : s.size = i :=
  Option.some.inj ((full_length s.size).symm.trans
    ((IteratorResize.measured image).symm.trans (width_iff.mp view)))

theorem populated (derived : Bool) (image : Image e le s b) (init : Initialized twice e le i s b t d)
    (fuel : i + n = s.size) :
    Runs machine (populate e twice derived i n) (memory s) () (memory t) := by
  induction init generalizing n with
  | @exit u _ j view =>
    have size := measured image view
    have empty : n = 0 := Nat.add_left_cancel (show j+n = j+0 from fuel.trans size)
    rw [empty,populate,Runs.read_iff,require_iff]
    exact ⟨size.symm,.done⟩
  | @body u a z first _ _ j len view lt computed cast wrote _ ih =>
    have size := measured image view
    have room : j < u.size := by rw [size]; exact lt
    cases n with
    | zero => exact False.elim ((Nat.ne_of_lt room) fuel)
    | succ n =>
      have changed := ResizeAccess.written_iff.mp wrote
      have next : j+1+n = a.size := by
        rw [Nat.add_right_comm]
        exact fuel.trans changed.size.symm
      rw [populate,Runs.read_iff,require_iff]
      exact ⟨room,ask_iff.mpr ⟨_,computed,require_iff.mpr ⟨rfl,ask_iff.mpr
        ⟨_,cast derived,Runs.bind_iff.mpr ⟨.normal (),_,Flow.VM.execution_iff.mp wrote.2.1,
          ih changed.stored next⟩⟩⟩⟩⟩

end JsProof.Test262.TypedSortResizeComposition
