import Test262ArraySparseExitMachine

/-!
The expected exception is the new object produced by the stop constructor.
Check its prototype and constructor property. Every later assertion queries
the returned heap and retains holes as absence rather than undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseExit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySearch (truncate toLength limit)

open Iteration.Indexed (read get_data)

def sees (h : Memory) (i : Nat) (k : Key) (v : V) :=
  decide (read h i k = some v)

def Reads (h : Memory) (i : Nat) (k : Key) (v : V) :=
  Get invoke h i k (.object i) h.nodes.length (.normal v,h)

theorem seen {h i k v} (ok : sees h i k v = true) : Reads h i k v :=
  get_data (of_decide_eq_true ok) _

def available (h : Memory) (m : Method) :=
  sees h arrayProto (key m.name) (.object functionId) &&
    sees h functionId (key "call") (.object callId)

def caught (h : Memory) (e : V) (t : Memory) : Bool :=
  match e with
  | .object i => decide (h.node i = none) && decide (t.extra.raised = some i) &&
      decide (t.node i = some {prototype:=some stopProto}) &&
      sees t i (key "constructor") (.object ctor)
  | _ => false

def Caught (h : Memory) (e : V) (t : Memory) :=
  ∃ i, e = .object i ∧ h.node i = none ∧ t.extra.raised = some i ∧
    t.node i = some {prototype:=some stopProto} ∧
    Reads t i (key "constructor") (.object ctor)

theorem identified {h e t} (ok : caught h e t = true) : Caught h e t := by
  cases e with
  | object i =>
    rw [caught,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ⟨i,rfl,of_decide_eq_true ok.1.1.1,of_decide_eq_true ok.1.1.2,
      of_decide_eq_true ok.1.2,seen ok.2⟩
  | _ => cases ok

def Probe.check (t : Memory) : Probe → Bool
  | .length s => s.resolve.any fun x => sees t src lengthKey (.primitive (.number x))
  | .value k s => sees t src k (.primitive (.text s))
  | .has k b => (search t src k t.nodes.length).any fun hit => decide (hit.isSome = b)

inductive Observed (t : Memory) : Probe → Prop where
  | length : s.Yields x → Reads t src lengthKey (.primitive (.number x)) → Observed t (.length s)
  | value : Reads t src k (.primitive (.text s)) → Observed t (.value k s)
  | has : Search t src k t.nodes.length hit → hit.isSome = b → Observed t (.has k b)

theorem observed {t p} (ok : Probe.check t p = true) : Observed t p := by
  cases p with
  | length s =>
    rw [Probe.check] at ok
    cases eq : s.resolve with
    | none => rw [eq] at ok;cases ok
    | some x => rw [eq] at ok;exact .length (Size.yields eq) (seen ok)
  | value => exact .value (seen ok)
  | has k b =>
    rw [Probe.check] at ok
    cases eq : search t src k t.nodes.length with
    | none => rw [eq] at ok;cases ok
    | some hit => rw [eq] at ok;exact .has (search_iff.mpr eq) (of_decide_eq_true ok)

def passed (edit : Edit) (h : Memory) (i : Nat) (m : Method) (checks : List Probe) :
    Option Memory := do
  guard (available h m)
  let (e,t) ← run edit h i m
  guard (caught h e t)
  guard (checks.all (Probe.check t))
  return t

structure Performed (edit : Edit) (h : Memory) (i : Nat) (m : Method) (checks : List Probe)
    (t : Memory) : Prop where
  method : Reads h arrayProto (key m.name) (.object functionId)
  call : Reads h functionId (key "call") (.object callId)
  thrown : ∃ e, Executed edit h i e t m ∧ Caught h e t
  assertions : ∀ p ∈ checks, Observed t p

theorem performed {edit h i m checks t} (ok : passed edit h i m checks = some t) :
    Performed edit h i m checks t := by
  obtain ⟨_,supported,tail⟩ := unpack ok
  obtain ⟨⟨e,u⟩,ran,tail⟩ := unpack tail
  obtain ⟨_,recognized,tail⟩ := unpack tail
  obtain ⟨_,result,eq⟩ := unpack tail
  cases eq
  obtain ⟨method,call⟩ := Bool.and_eq_true_iff.mp (guarded supported)
  have all := guarded result
  rw [Values.checked_all] at all
  exact ⟨seen method,seen call,⟨e,executed ran,identified (guarded recognized)⟩,
    fun p mem => observed (all p mem)⟩

end JsProof.Test262.ArraySparseExit
