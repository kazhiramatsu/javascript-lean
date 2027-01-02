import FlowTypedImmutableEvent
import Test262TypedImmutableDefine

/-! The helper considers all sixteen masks. The value override has
three alternatives, including negative zero. Only disjoint changes
that touch at least one field reach a rejected definition. -/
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

def Check (lock : Protection) (a : Snapshot) (m : Mask) (d : Change)
    (b : Bool) (alt : Text) (reflect bad : Bool) :=
  Gather (bag m d b alt) (edited m d b alt) ∧
  ∀ ev ∈ order reflect bad, Seen lock a m d b alt ev

theorem check_iff : Check lock a m d b alt reflect bad ↔ Probe lock a m d b alt reflect bad :=
  ⟨fun ok => ⟨gather_iff.mp ok.1,fun ev mem => seen_iff.mp (ok.2 ev mem)⟩,
    fun ok => ⟨gather_iff.mpr ok.1,fun ev mem => seen_iff.mpr (ok.2 ev mem)⟩⟩

structure Checks (lock : Protection) (a : Snapshot) (b : Bool) (alt : Text) : Prop where
  initial : Current lock a b
  count : copies.length = 16 ∧ changes.length = 24 ∧ failures.length = 92
  copied : ∀ reflect, ∀ m ∈ copies, Check lock a m unchanged b alt reflect false
  rejected : ∀ reflect, ∀ m ∈ copies, ∀ d ∈ denied m,
    d.touch = true ∧ d.overlap m = false ∧ Check lock a m d b alt reflect true

theorem checks_iff : Checks lock a b alt ↔ Complete lock a b alt := by
  constructor
  · intro x
    refine ⟨current_iff.mp x.initial,x.count,
      fun r m ok => check_iff.mp (x.copied r m ok),?_⟩
    intro r m src d inD
    obtain ⟨u,v,h⟩ := x.rejected r m src d inD
    exact ⟨u,v,check_iff.mp h⟩
  · intro x
    refine ⟨current_iff.mpr x.initial,x.count,
      fun r m ok => check_iff.mpr (x.copied r m ok),?_⟩
    intro r m src d inD
    obtain ⟨u,v,h⟩ := x.rejected r m src d inD
    exact ⟨u,v,check_iff.mpr h⟩

end JsProof.Test262.ImmutableDefineFlow
