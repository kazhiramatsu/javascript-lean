import FlowTypedImmutableChecks
import FlowTypedFillBytes

/-! A fully locked location returns the same attribute bits and
decoded data on every pointwise-equivalent store. The invalid-index
branch rejects independently of those bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableDefineFlow
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch effect)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {i : Nat}
open Objects.Properties (Fields)
open TypedArrayWrite (Layout State Primitive fromHeap fromView)
variable {fields : Fields} {c : Layout} {hook : Primitive S} {s t : State S}
  {reply : Objects.Completion Bool}
open Objects.Assign (indexKey)
open Objects.Properties (Hooks)
open TypedImmutableDefine (Event observed readBack Defined Probe Mask Change edited bag order zero)
open TypedImmutableIndex (frozen)
open Values (Text)
open Flow.Linear (machine)
variable {m : Mask} {d : Change} {b reflect bad answer : Bool} {alt : Text}
  {hooks : Hooks S} {event : Event}
open Objects.TypedArrays.Immutable (World)
open Objects.TypedArrays (Element Witness)
open TypedImmutableDefine (copies changes failures denied unchanged Complete)
open TypedImmutableGate (full)
open Flow (Runs)
variable {le : Bool} {e : Element} {w z : World} {kinds : Witness}
  {p : TypedImmutableDefine.Program}

def snap (w : World) (v : Witness) (le : Bool) : Snapshot := ⟨v,le,w.bytes⟩

structure Same (v : Witness) (w z : World) : Prop where
  old : w.locked v.view.buffer = true
  fresh : z.locked v.view.buffer = true
  bytes : TypedFill.Same z.bytes w.bytes

theorem Same.descriptor (eq : Same kinds w z) (le : Bool) (n : Number) :
    TypedImmutableIndex.descriptor z.locked (snap z kinds le) n =
      TypedImmutableIndex.descriptor w.locked (snap w kinds le) n := by
  unfold TypedImmutableIndex.descriptor snap
  dsimp only
  rw [eq.old,eq.fresh]
  cases locate kinds n <;> try rfl
  dsimp only
  rw [TypedFill.same_value eq.bytes]

theorem Same.current (eq : Same kinds w z) (ok : Current w.locked (snap w kinds le) b) :
    Current z.locked (snap z kinds le) b := by
  intro S h
  have key := (TypedSearch.key_proof (show 0 < 10 by decide)).canonical
  have old := ImmutableProbe.own_iff.mp (ok S h)
  rw [TypedImmutableIndex.own_numeric _ _ _ key] at old
  rw [ImmutableProbe.own_iff,TypedImmutableIndex.own_numeric _ _ _ key,eq.descriptor]
  exact old

theorem Same.apply (eq : Same kinds w z) (ok : Apply w.locked (snap w kinds le) fields answer) :
    Apply z.locked (snap z kinds le) fields answer := by
  intro S h g
  have key := (TypedSearch.key_proof (show 0 < 10 by decide)).canonical
  have old := define_iff.mp (ok S h g)
  rw [define_iff]
  rw [TypedImmutableIndex.define,key.run] at old ⊢
  have rule (q : World) (yes : q.locked kinds.view.buffer = true) :
      TypedImmutableIndex.defineAt q.locked g (fromView (snap q kinds le))
        (fromHeap (snap q kinds le) h) (.ofNat 0) fields =
      some (.normal (match TypedArrayWrite.position kinds (.ofNat 0) with
        | none => false
        | some _ => (Objects.Properties.validate false
            (TypedImmutableIndex.descriptor q.locked (snap q kinds le) (.ofNat 0)) fields).isSome),
        fromHeap (snap q kinds le) h) := by
    rw [TypedImmutableIndex.defineAt]
    rw [show (fromView (snap q kinds le)).record (fromHeap (snap q kinds le) h) = kinds from rfl]
    cases TypedArrayWrite.position kinds (.ofNat 0) with
    | none => rfl
    | some _ =>
      dsimp only
      rw [ite_eq_left (show q.locked (fromView (snap q kinds le)).view.buffer = true from yes)]
      rfl
  dsimp only [Bind.bind,Option.bind] at old ⊢
  rw [rule w eq.old] at old
  rw [rule z eq.fresh,eq.descriptor]
  exact congrArg (fun value => some (value,fromHeap (snap z kinds le) h))
    (Prod.mk.inj (Option.some.inj old)).1

theorem Same.check (eq : Same kinds w z)
    (ok : Check w.locked (snap w kinds le) m d b alt reflect bad) :
    Check z.locked (snap z kinds le) m d b alt reflect bad := by
  refine ⟨ok.1,?_⟩
  intro ev mem
  have now := ok.2 ev mem
  cases ev with
  | reflect => exact eq.apply now
  | describe => exact now
  | get => exact eq.current now
  | direct =>
    obtain ⟨v,apply,expect⟩ := now
    exact ⟨v,eq.apply apply,expect⟩

theorem Same.checks (eq : Same kinds w z)
    (ok : Checks w.locked (snap w kinds le) b alt) : Checks z.locked (snap z kinds le) b alt :=
  ⟨eq.current ok.initial,ok.count,fun r m mem => eq.check (ok.copied r m mem),
    fun r m mem d sub => let k := ok.rejected r m mem d sub
      ⟨k.1,k.2.1,eq.check k.2.2⟩⟩

end JsProof.Test262.ImmutableDefineFlow
