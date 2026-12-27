import Test262TypedArrayUpdateDetachFrozen

/-! Successful execution always contains one matching host step.
An explicit detach uses the original live descriptor if one was
captured. During conversion the host step occurs inside the hook
and precedes the final index check. The suffix gets no live alias. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdateDetach
open Objects TypedArrays
open TypedArrayFamily (Family Visits)
open TypedArrayWrite (State Layout fromHeap fromView)
open TypedArrayUpdate (Trace image)

structure Program where
  family : Family
  cells : List Values.Datum
  trigger : Trigger
  ops : List TypedArrayUpdate.Op
  marker : Option Bool
  deriving Repr, Lean.ToExpr

def Program.sample (p : Program) : TypedArrayIndex.Sample := ⟨p.family,false,false,false,p.cells⟩

def markerOK (expected : Option Bool) (actual : Bool) : Prop :=
  ∀ b, expected = some b → actual = b

def matchesMarker (expected : Option Bool) (actual : Bool) :=
  match expected with
  | none => true
  | some b => decide (actual = b)

theorem marker_iff : matchesMarker expected b = true ↔ markerOK expected b := by
  cases expected with
  | none => exact ⟨(fun _ _ bad => by cases bad),fun _ => rfl⟩
  | some expected =>
    rw [matchesMarker,decide_eq_true_eq]
    exact ⟨(fun same _ eq => same.trans (Option.some.inj eq)),fun ok => ok _ rfl⟩

def check (p : Program) := decide (p.family ≠ .all) && p.sample.check &&
  matchesMarker p.marker p.trigger.writes &&
  match p.trigger.prepare (image p.sample) with
  | none => false
  | some slot => (TypedArrayUpdate.run p.ops ⟨(image p.sample).detach,slot⟩).isSome

def Complete (p : Program) (c : Layout) (s : State Bool) :=
  let after := off s p.trigger.writes
  ∃ slot saved, Caused c s p.trigger slot ∧ Trace c after slot p.ops after saved ∧
    markerOK p.marker after.heap.extra

def Visit (p : Program) (little : Bool) (k : Element) :=
  ∃ mem, TypedArrayIndex.Prepared p.sample k .passthrough little mem ∧
    TypedArraySetup.Detached (p.sample.request.layout k .passthrough) (p.sample.request.capacity k) ∧
    let a := p.sample.snapshot k .passthrough little mem
    ∀ (h : Heap Bool), h.extra = false → Complete p (fromView a) (fromHeap a h)

def Verified (p : Program) :=
  ∀ (half little : Bool), Visits (Visit p little) (p.family.elements half)

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,marker_iff] at ok
  obtain ⟨⟨⟨simple,ready⟩,marker⟩,done⟩ := ok
  cases prepared : p.trigger.prepare (image p.sample) with
  | none => rw [prepared] at done;cases done
  | some slot =>
    rw [prepared] at done;dsimp only at done
    obtain ⟨result,ran⟩ := TypedArrayUpdate.present done
    intro half little
    apply TypedArrayFamily.visits_iff.mpr
    intro k member
    have allowed := ((p.family.admitted k half).mp member).1
    obtain ⟨mem,built⟩ := TypedArrayIndex.prepared ready member
      (TypedArrayIndex.first_factory p.sample) little
    refine ⟨mem,built,TypedArraySetup.detach _ _,?_⟩
    intro a h init
    have mirror := TypedArrayUpdate.prepared built simple allowed h
    have start := caused mirror prepared
    obtain ⟨t,trace,_⟩ := TypedArrayUpdate.trace (r := ⟨(image p.sample).detach,slot⟩)
      (matching mirror p.trigger.writes) ran
    have same := unchanged rfl trace
    cases same
    refine ⟨slot,result.saved,start,trace,?_⟩
    rw [(off_frame _ _).2.2.2]
    change markerOK p.marker (p.trigger.writes || h.extra)
    rw [init,Bool.or_false];exact marker

end JsProof.Test262.TypedArrayUpdateDetach
