import FlowTypedSetTablesEntry
import Test262TypedSetSlotsCells

/-! Dispatch typed sources under arbitrary user callbacks and node
layouts. Copy from the frozen source if the backing store aliases. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlotsComposition
open TypedSetSlots
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open ByteConversions (Column atIndex)
variable {h t : Bytes} {a b : Witness} {i j n m : Nat} {v : V} {le : Bool}
  {xs ys : Column} {f : Factory} {e : Element} {p : TypedSetSlots.Program}
open TypedStaticStore (record)
open TypedSetCopy (fresh merge slots load Pair)
open Flow.TypedTransfer (standard standard_models Models Execution execution_iff)
open TypedSetTablesComposition (Created created_iff convert convert_effect)
open TypedSetCopyComposition (read contents_iff)
open Flow.TypedTransfer (Cloned cloned_iff)
variable {c : Element} {g : Factory} {src old last : Bytes} {on : Bool}

def port (a b : Witness) (le : Bool) (calls : Objects.Calls Bytes) :=
  { standard (configured a b le calls) with
    copy := if a.view.element = b.view.element then
        Flow.TypedTransfer.copyBytes (slots a b) (load a b)
      else TypedSetTablesComposition.copy a b le }

theorem models (a b : Witness) (le : Bool) (calls : Objects.Calls Bytes) :
    Models (port a b le calls) (configured a b le calls) := by
  have base := standard_models (configured a b le calls)
  refine ⟨base.fire,base.number,base.box,base.put,?_⟩
  intro dst off src n h
  by_cases eq : a.view.element = b.view.element
  · unfold port configured
    rw [ite_eq_left eq,ite_eq_left eq]
    exact Flow.TypedTransfer.copy_effect _ _ _ _ _ _ _
  · unfold port configured
    rw [ite_eq_right eq,ite_eq_right eq]
    exact TypedSetTablesComposition.copy_effect _ _ _ _ _ _ _ _

def Quiet (a b : Witness) (le : Bool) (h t : Bytes) (n m : Nat) :=
  Pair a b n m ∧
  (∀ nodes calls, Execution (port a b le calls) (remote a b .undef) (configured a b le calls)
    ⟨nodes,h⟩ .start ⟨.result,.normal,⟨nodes,t⟩⟩) ∧
  (a.view.element = b.view.element → Cloned a b 0 n m h t) ∧
  (a.view.element ≠ b.view.element → Trace (convert a b le h 0 0 n) h () t)

theorem quiet_iff : Quiet a b le h t n m ↔ Silent a b le h t n m := by
  constructor
  · rintro ⟨fit,run,raw,change⟩
    refine ⟨fit,fun nodes calls => (execution_iff (models _ _ _ _)).mp (run nodes calls),
      fun eq => cloned_iff.mp (raw eq),fun diff => ?_⟩
    rw [← convert_effect]
    exact Flow.Linear.store_trace.mp (change diff)
  · intro ok
    refine ⟨ok.fit,fun nodes calls =>
      (execution_iff (models _ _ _ _)).mpr (ok.dispatch nodes calls),
      fun eq => cloned_iff.mpr (ok.bits eq),fun diff => ?_⟩
    apply Flow.Linear.store_trace.mpr
    rw [convert_effect]
    exact ok.numeric diff

def Copy (xs : Column) (c e : Element) (f g : Factory) (le : Bool) (src old last : Bytes) :=
  Created .factory xs c g le src ∧
  Trace (read (fresh xs.length c g) le (merge src old) 0 xs) () () () ∧
  Quiet (fresh xs.length c g) (record 2 e f) le (merge src old) last xs.length 2 ∧
  Trace (read (record 2 e f) le last 0 xs) () () ()

theorem copy_iff : Copy xs c e f g le src old last ↔ External xs c e f g le src old last := by
  rw [Copy,created_iff,contents_iff,quiet_iff,contents_iff]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ok => ⟨ok.created,ok.original,ok.copied,ok.read⟩⟩

def Extra (xs : Column) (e : Element) (f : Factory) (le : Bool) (old : Bytes) (on : Bool) :=
  on = true → ∃ src later last, Copy xs (other e) e f .passthrough le src old later ∧
    Quiet (aliasing (record 2 e f)) (record 2 e f) le later last 2 2

theorem extra_iff : Extra xs e f le old on ↔ Additional xs e f le old on := by
  constructor
  · intro ok
    cases on with
    | false => exact .finish
    | true =>
      obtain ⟨_,_,_,copy,step⟩ := ok rfl
      exact .more (copy_iff.mp copy) (quiet_iff.mp step)
  · intro ok
    cases ok with
    | finish => exact fun he => nomatch he
    | more first second => exact fun _ => ⟨_,_,_,copy_iff.mpr first,quiet_iff.mpr second⟩

def Copies (p : TypedSetSlots.Program) (e : Element) (f : Factory) :=
  ∀ le, ∃ src last, Copy p.values e e f f le src Objects.DataViews.zeros last ∧
    Extra p.values e f le last p.byte

theorem copies_iff : Copies p e f ↔ Typed p e f := by
  constructor
  · intro ok le
    obtain ⟨src,last,copy,extra⟩ := ok le
    exact ⟨src,last,copy_iff.mp copy,extra_iff.mp extra⟩
  · intro ok le
    obtain ⟨src,last,copy,extra⟩ := ok le
    exact ⟨src,last,copy_iff.mpr copy,extra_iff.mpr extra⟩

end JsProof.Test262.TypedSetSlotsComposition
