import Test262TypedImmutableAtomicNotify
import ObjectExoticPrimitive
import ObjectArrayEnds

/-!
The two notification operands are ordinary objects with own valueOf methods. ToPrimitive checks the absent symbol first, then calls each method with its original receiver and no arguments. The host array of messages reflects the two appends in that order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableAtomic
open Values (Text Number)
open Objects (Heap ObjectId)
open Objects.TypedArrays (Element Witness Slots)
open Objects.TypedArrays.Immutable (Access World Transferred)
open GeneratorMeta (V unpack repack guarded)
open Assignments (ascii)
open AtomicAccess (Request Fault Location)
open TypedArrayFamily (Family Features Visits)

open Objects.Conversion (Operations valueOfKey)
open Objects.Conversion.Exotic (Converts run_iff)

abbrev Log := List Text
abbrev Store := Heap Log

/-- Objects 4 and 5 own the two ordinary methods 6 and 7. Objects
0 through 3 are reserved for the storage projection. Object 8 is
the logged array, whose dense contents live in extra. -/
def realm (log : Log) : Store :=
  { extra := log
    nodes := [{},{},{},{},
      {properties := [(valueOfKey,.fresh (.object 6))]},
      {properties := [(valueOfKey,.fresh (.object 7))]},
      {},{},{}] }

def append (h : Store) (item : Text) : Store := {h with extra := h.extra ++ [item]}

def methods (a b : Text) : Operations Log where
  get := fun h obj key =>
    Objects.get (fun _ _ _ t => (.typeError,t)) h obj key (.object obj) 2
  callable := fun _ v => decide (v = .object 6 ∨ v = .object 7)
  call := fun h method receiver args =>
    match method,receiver,args with
    | .object 6,.object 4,[] => some (.normal (.primitive (.number .posZero)),append h a)
    | .object 7,.object 5,[] => some (.normal (.primitive (.number (.ofNat 1))),append h b)
    | _,_,_ => none

def Pushed (i : Nat) (s : Text) :=
  (Objects.ArrayEnds.insert 8 i i [.primitive (.text s)]).script =
    [.put 8 i (.primitive (.text s)),.resize 8 (i+1)]

theorem pushes (i : Nat) (s : Text) : Pushed i s :=
  Objects.ArrayEnds.push 8 i [.primitive (.text s)]

def indexRequest (a : Text) : Request Store :=
  fun h => (AtomicAccess.numberIndex .posZero,append h a)

def countRequest (b : Text) : ConvertCount Store :=
  fun h => (.ok (.ofNat 1),append h b)

structure Coerced (a b : Text) (log : Log) : Prop where
  index : Converts (methods a b) 1 (realm log) (some .number) (.object 4)
    (.normal (.primitive (.number .posZero)),realm (log ++ [a]))
  converted : indexRequest a (realm log) = (.ok 0,realm (log ++ [a]))
  count : Converts (methods a b) 1 (realm (log ++ [a])) (some .number) (.object 5)
    (.normal (.primitive (.number (.ofNat 1))),realm (log ++ [a,b]))
  normalized : countRequest b (realm (log ++ [a])) = (.ok (.ofNat 1),realm (log ++ [a,b]))
  first : Pushed log.length a
  second : Pushed (log.length+1) b

theorem coerced (a b : Text) (log : Log) : Coerced a b log := by
  refine ⟨run_iff.mp rfl,rfl,run_iff.mp ?_,?_,pushes _ _,pushes _ _⟩
  · change some ((.normal (.primitive (.number (.ofNat 1))),realm ((log ++ [a]) ++ [b])) : Objects.Outcome Log V) = _
    rw [List.append_assoc]
    rfl
  · change (Except.ok (Number.ofNat 1),realm ((log ++ [a]) ++ [b])) = _
    rw [List.append_assoc]
    rfl

structure Notified (e : Element) (w : World) (a b : Text) : Prop where
  lane : Waitable e
  hooks : Coerced a b []
  returned : notify (TypedImmutableGate.slots e 8) w (.object 3)
    (indexRequest a) (countRequest b) (realm []) =
    (.ok ⟨⟨TypedImmutableGate.full e 8 1,0,0⟩,.finite 1,0⟩,realm [a,b])

theorem notified (built : Ready e 8 w) (yes : Waitable e) (a b : Text) :
    Notified e w a b := by
  have hooks := coerced a b []
  refine ⟨yes,hooks,(notified_iff built yes).mpr
    ⟨0,realm [a],Number.ofNat 1,hooks.converted,by decide,hooks.normalized,?_⟩⟩
  change Receipt.mk _ (.finite 1) 0 = Receipt.mk _ _ 0
  simp only [AtomicAccess.Checked.loc,TypedImmutableGate.full,Nat.zero_mul,Nat.zero_add]
  rfl

end JsProof.Test262.TypedImmutableAtomic
