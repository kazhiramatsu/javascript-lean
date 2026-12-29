import Test262TypedSetCoerceRealm
import Test262TypedSpan

/-!
SetTypedArrayFromArrayLike invokes each ordinary Get and Set in order.
The target is constructed directly by length. The supplied factory only
participates in the expected typed array. Replay the writes under all
admissible byte choices and compare every index in both arrays.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedArrays.Transfer (Context End Ops Runs)
open TypedSetStore (Concrete Representative image)
open TypedSetGate (isBig)
open TypedArrayIndex (Sample Prepared)
open TypedSetStore (Applied)
open DataViews (Bytes Admits replay)
open TypedStaticStore (record)
open TypedSpan (Indexed)

def Program.zeros (p : Program) :=
  List.replicate p.values.length (TypedCallback.FamilyZero p.kind)

def Program.present (p : Program) : Sample := ⟨p.kind,true,false,false,p.expected⟩

def Program.evaluate (p : Program) :=
  TypedArrays.Transfer.run context p.machine 48 p.memory .start

def Program.accepted (p : Program) (z : End (State Trace)) :=
  decide (z.phase = .result ∧ z.status = .normal ∧
    z.heap.extra.data.reverse = methods 0 p.values ∧
    z.heap.extra.detached = false ∧ z.heap.node 0 = some p.source ∧
    image p.zeros z.heap.extra.edits = p.expected) &&
  TypedSetStore.admitted p.kind p.zeros z.heap.extra.edits

def verify (p : Program) := decide (p.kind ≠ .all ∧ p.expected.length ≤ 10) &&
  p.present.check && p.evaluate.any p.accepted

def Program.Final (p : Program) (e : Element) (h : Mem) : Prop :=
  let w := record p.zeros.length e .passthrough
  ∀ le, ∃ log, Applied w le p.zeros h.extra.edits log ∧
    w.length = some p.expected.length ∧
    ∀ pick, Admits pick log → Indexed w le (replay pick log) p.expected

structure Instance (p : Program) (f : Factory) (e : Element) : Prop where
  target : TypedArraySetup.Built (.direct p.values.length) e f
  receiver : Representative p.machine p.values.length e .passthrough
  compared : ∀ le, ∃ mem, Prepared p.present e f le mem ∧
    Indexed (p.present.record e f) le mem p.expected
  called : ∃ z : End (State Trace), Runs context p.machine p.memory .start z ∧
    z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.data.reverse = methods 0 p.values ∧
    z.heap.extra.detached = false ∧ z.heap.node 0 = some p.source ∧
    Concrete p.zeros z.heap.extra.edits e .passthrough ∧ p.Final e z.heap

variable {p : Program} {flags : Features} {half : Bool} {e : Element} {f : Factory}

theorem invoked (ok : verify p = true) (seen : e ∈ p.kind.elements half)
    (choice : f ∈ factories .mutable flags) : Instance p f e := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨single,bound⟩,expected⟩,run⟩ := ok
  cases done : p.evaluate with
  | none => rw [done] at run;cases run
  | some z =>
    rw [done] at run
    change p.accepted z = true at run
    rw [Program.accepted,Bool.and_eq_true,decide_eq_true_eq] at run
    obtain ⟨⟨phase,status,calls,live,source,same⟩,checks⟩ := run
    have bytes := TypedSetStore.concrete (f:=.passthrough) (flags:=⟨true,true,false⟩)
      checks seen (by decide)
    have length : (record p.values.length e .passthrough).length = some p.values.length := by
      simpa only [Program.zeros,List.length_replicate] using bytes.length
    have size : p.values.length ≤ 10 := by
      simpa only [Program.zeros,List.length_replicate] using (TypedSetStore.each checks seen).1
    have link := TypedSetStore.represented p.hooks single seen length
    refine ⟨TypedArraySetup.built (flags:=flags) ?_ choice,⟨link.brand,link.current⟩,?_,z,
      TypedArrays.Transfer.sound (n:=48) done,phase,status,calls,live,source,bytes,?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_trans size (by decide : 10 ≤ 4096)),rfl⟩
    · intro le
      obtain ⟨m,ready⟩ := TypedArrayIndex.prepared (s:=p.present) (flags:=flags)
        (half:=half) expected seen choice le
      exact ⟨m,ready,TypedSpan.indexed ready.length bound fun i _ hit => ready.liveValue rfl i hit⟩
    · intro le
      obtain ⟨log,ran⟩ := bytes.replay le
      have view := ran.readable
      refine ⟨log,ran,?_,?_⟩
      · rw [← same];exact view.size
      · intro pick allowed;rw [← same]
        exact TypedSpan.indexed view.size view.small (view.all pick allowed)
end JsProof.Test262.TypedSetCoerce
