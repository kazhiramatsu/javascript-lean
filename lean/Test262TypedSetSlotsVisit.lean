import Test262TypedSetSlotsCells

/-!
Source arrays use the ordinary path. Its hooks count any invocation.
A completed read of the instance shadow would increase the same counter.
All successful array writes replay against per-constructor view layouts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlots
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
open TypedSetTables (recode writeOne active)
open TypedSetStore (State Hooks Edits Concrete Representative)
open TypedArrays.Transfer (raw_step)
open TypedArrayFamily (parentNode holderNode)
open Properties (Applied Fields)
open TypedCallbackLength (ownBase)

open TypedArrays.Transfer (Context End)
open TypedSetGate (Origin)

def hooks (answer : Nat) : Hooks Nat where
  call _ _ _ h := (.normal (num answer),{h with extra:={h.extra with data:=h.extra.data+1}})
  callable _ := true

def Program.origin (p : Program) := Origin.array p.values

def Program.ctx (p : Program) : Context := ⟨target,p.origin.value,.undef⟩

def Program.heap (p : Program) : Heap (State Nat) :=
  ⟨(TypedSetGate.initial .bare p.origin).nodes,{data:=0}⟩

def Program.ops (p : Program) := TypedSetStore.ops p.k 2 (hooks p.answer)

def evaluate (p : Program) :=
  TypedArrays.Transfer.run p.ctx p.ops 20 p.heap .start

def accepted (p : Program) (z : End (State Nat)) :=
  decide (z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.data = 0 ∧
    z.heap.extra.detached = false ∧ TypedSetStore.image (zeroes p.k) z.heap.extra.edits = p.values) &&
  TypedSetStore.admitted p.k (zeroes p.k) z.heap.extra.edits

structure Ordinary (p : Program) (e : Element) (f : Factory) : Prop where
  receiver : Representative p.ops 2 e f
  actual : ∃ z : End (State Nat), Runs p.ctx p.ops p.heap .start z ∧
    z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.data = 0 ∧
    z.heap.extra.detached = false ∧ TypedSetStore.image (zeroes p.k) z.heap.extra.edits = p.values ∧
    Concrete (zeroes p.k) z.heap.extra.edits e f

def admissible (p : Program) :=
  decide (p.k ≠ .all ∧ p.total = 0 ∧ (p.onSource = true → p.typed = true) ∧
    (p.byte = true → p.typed = true) ∧
    (p.mutable = true → p.k = .big ∧ p.byte = true ∧ p.onSource = false))

def verify (p : Program) :=
  admissible p && Literal p.values &&
    if p.typed then (p.k.elements true).all (Ready p.values)
    else (evaluate p).any (accepted p)

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  installation : Installation e p.byte p.answer
  secondary : p.byte = true → p.onSource = true → Installation (other e) p.byte p.answer
  receiver : TypedArraySetup.Built (.via 2) e f
  method : ∀ cap, TypedSetGate.Lookup (TypedStaticStore.layout 2 e f) cap
  plain : p.typed = false → Ordinary p e f
  source : p.typed = true → Typed p e f

variable {e : Element} {f : Factory} {flags : Features} {half : Bool} {p : Program}

theorem ordinary (single : p.k ≠ .all) (ok : (evaluate p).any (accepted p) = true)
    (seen : e ∈ p.k.elements half) (choice : f ∈ factories .mutable flags) : Ordinary p e f := by
  cases run : evaluate p with
  | none => rw [run] at ok;cases ok
  | some z =>
    rw [run] at ok
    change accepted p z = true at ok
    rw [accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
    have bytes := TypedSetStore.concrete ok.2 seen choice
    obtain ⟨⟨phase,status,calls,live,contents⟩,_⟩ := ok
    exact ⟨TypedSetStore.represented _ single seen bytes.length,z,
      TypedArrays.Transfer.sound (n:=20) run,phase,status,calls,live,contents,bytes⟩

theorem visit (ok : verify p = true) (seen : e ∈ p.k.elements half)
    (choice : f ∈ factories .mutable flags) : Visit p e f := by
  obtain ⟨ok,code⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨mode,lit⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨installation _ _ _,fun _ _ => installation _ _ _,
    TypedArraySetup.built (TypedStaticStore.sized e (by decide)) choice,
    fun _ => TypedSetGate.lookup _ _,?_,?_⟩
  · intro plain
    rw [plain] at code
    exact ordinary (of_decide_eq_true mode).1 code seen choice
  intro source
  rw [source,ite_eq_left rfl] at code
  have member := (p.k.admitted e true).mpr ⟨((p.k.admitted _ _).mp seen).1,.inl rfl⟩
  exact typed lit ((Values.checked_all _ _).mp code _ member) choice
end JsProof.Test262.TypedSetSlots
