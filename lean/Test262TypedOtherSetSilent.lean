import Test262TypedOtherSetTyped

/-!
The zero counter really excludes an input valueOf call. Any successful
element write through that reference would increment it, even if the
resulting bytes happened to equal the prior bytes. Substitution of an
arbitrary conversion hook at a skipped receiver is therefore harmless.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId target firstId secondId)
open TypedColumn (lane ready normalize Normalized Converts Built image)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
open TypedArrayStates (callbackId)
open TypedArrayWrite (Layout State fromHeap fromView)

open TypedArrayWrite (defineAt defineAt_iff ElementWrite)

variable {a : Snapshot} {x : Index} {big : Bool} {s t : State Nat}
    {c : Layout} {n : Number} {d : Fields} {yes : Bool}

theorem increment (ok : ElementWrite (cast big) c s n tracked (.normal yes,t)) :
    t.heap.extra = s.heap.extra+1 := by
  obtain ⟨_,u,_,converted,mutation⟩ := TypedArrayWrite.successful ok
  have changed : u.heap.extra = s.heap.extra+1 := by
    cases converted with
    | scalar first _ =>
      have eq : TypedArrayWrite.raw (cast big) s tracked =
          some (.normal (unbox big),{s with heap := {s.heap with extra := s.heap.extra+1}}) := rfl
      rw [eq] at first;cases first;rfl
  cases mutation <;> exact changed

theorem silent_definition (kept : t.heap.extra = s.heap.extra)
    (value : d.value = some tracked)
    (run : defineAt (cast big) c s n d = some (.normal yes,t)) :
    t = s ∧ yes = false ∧ ∀ hook, defineAt hook c s n d = some (.normal false,s) := by
  cases defineAt_iff.mp run with
  | invalid no => exact ⟨rfl,rfl,fun _ => defineAt_iff.mpr (.invalid no)⟩
  | denied valid no => exact ⟨rfl,rfl,fun _ => defineAt_iff.mpr (.denied valid no)⟩
  | empty _ _ empty => rw [empty] at value;cases value
  | value _ _ seen wrote =>
    cases Option.some.inj (seen.symm.trans value)
    exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) (kept.symm.trans (increment wrote)))

def replace (c : Layout) (hook : TypedArrayWrite.Primitive Nat) (x : Index) :
    Receiver (State Nat) where
  own s := (c.snapshot s).descriptor x.number
  define s d := do
    let (.normal result,t) ← defineAt hook c s x.number d | none
    return (result,t)

theorem silent_backend (kept : t.heap.extra = s.heap.extra)
    (value : d.value = some tracked)
    (run : (typed c big x).define s d = some (yes,t)) :
    t = s ∧ ∀ hook, (replace c hook x).define s d = some (yes,t) := by
  obtain ⟨⟨result,u⟩,effect,last⟩ := Assign.bind_some_iff.mp run
  cases result with
  | typeError | throwValue => cases last
  | normal accepted =>
    cases last
    obtain ⟨rfl,rfl,unchanged⟩ := silent_definition kept value effect
    refine ⟨rfl,fun hook => ?_⟩
    simp only [replace,unchanged]
    rfl

theorem silent {mode : Action} (kept : t.heap.extra = s.heap.extra)
    (run : perform (typed c big x) s tracked mode = some (yes,t)) :
    t = s ∧ ∀ hook, perform (replace c hook x) s tracked mode = some (yes,t) := by
  cases mode with
  | skip | deny => cases run; exact ⟨rfl,fun _ => rfl⟩
  | create => exact silent_backend (d:=create tracked) kept rfl run
  | update => exact silent_backend (d:=update tracked) kept rfl run

theorem TypedEffect.unchanged {e : Element} {le two : Bool} {claim : Claim}
    (passed : TypedEffect a e le big x two claim) (input : claim.wrapper = false) :
    ∃ b mode, Produced e le (scalar big 1) (scalar big 1) two b ∧
      ∀ hook, Routed a x.key x.number callbackId tracked (replace (fromView b) hook x)
        (load b 0) mode claim.command.expects (load b 0) := by
  obtain ⟨b,mode,after,made,routed,kept,_⟩ := passed
  have run := routed.result
  rw [Claim.value,input] at run
  obtain ⟨rfl,same⟩ := silent (s:=load b 0) kept run
  have ch := selected_iff.mpr routed.chosen
  exact ⟨b,mode,made,fun hook => ⟨routed.classified,routed.different,
    selected_iff.mp ch,same hook⟩⟩
end JsProof.Test262.TypedOtherSet
