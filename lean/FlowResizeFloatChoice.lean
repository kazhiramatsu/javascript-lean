import FlowResizeFloatStandard
import FlowLinearFetch
import FlowTypedStorageReplay
import FlowTypedCallbackInit

/-! Each stored word is checked against its format. Carry the chosen
NaN encoding explicitly per update. The posted memory must agree at
every byte, including all other buffers, with the VM write. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFloat
open IteratorFloat (Entry Assertion Contents item state span room layout assign fill blank)
open IteratorResize (owner)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros Encoding Update Admits Stores)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {n i : Nat} {h t u : Bytes}
  {p : IteratorFloat.Program} {x : Entry} {xs : List Entry} {a : Assertion}
  {checks : List Assertion} {data : Contents}
open TypedStorage (applyWord apply_word)
open TypedFill (Same stored_image)
open IteratorFloat (Applied update)
open TypedWriteComposition (cast cast_iff)
variable {word : Nat} {nan : Bool} {log : Update} {pick : Encoding}

def Stored (log : Update) (pick : Encoding) (h t : Bytes) :=
  ∃ u, Trace (applyWord log (pick log)) h () u ∧ Same u t

theorem stored_iff :
    Stored log pick h t ↔ Admits pick [log] ∧ Stores log.span (pick log) h t := by
  constructor
  · rintro ⟨u,ran,eq⟩
    obtain ⟨allowed,rfl⟩ := apply_word.mp ran
    refine ⟨?_,stored_image (log.span.stores _ h) eq⟩
    intro entry hit
    cases hit with
    | head => exact allowed
    | tail _ m => cases m
  · rintro ⟨allowed,write⟩
    exact ⟨_,apply_word.mpr ⟨allowed _ (.head _),rfl⟩,(log.span.stores _ h).unique write⟩

def encode (n : Nat) (e : Element) (le : Bool) (h : Bytes) (x : Entry) : Code Unit (Nat × Bool) :=
  require (TypedArrayIndex.locate (state n e le h).record (.ofNat x.index) = .hit x.index) <|
  fetch ((format e).encode (item x.value)) fun pair =>
    require ((format e).decode pair.1 = item x.value) (.done pair)

theorem encode_iff :
    Trace (encode n e le h x) () (word,nan) () ↔
      TypedArrayIndex.Valid (state n e le h).record (.ofNat x.index) x.index ∧
      (format e).encode (item x.value) = some (word,nan) ∧
      (format e).decode word = item x.value := by
  rw [Trace,Flow.VM.execution_iff,encode,require_iff,TypedArrayIndex.valid_iff,
    Flow.Linear.fetch_runs]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨pair,encoded,rest⟩
    obtain ⟨valid,done⟩ := require_iff.mp rest
    cases done
    exact ⟨encoded,valid⟩
  · rintro ⟨encoded,valid⟩
    exact ⟨_,encoded,require_iff.mpr ⟨valid,.done⟩⟩

def Updated (n : Nat) (e : Element) (le : Bool) (h : Bytes) (x : Entry) (t : Bytes) :=
  (n ≤ x.index ∧ h = t ∧ Trace (write e le x) (room n e h) () (room n e t)) ∨
  (Trace (cast IteratorFloat.inert (layout e le) (item x.value)) (room n e h)
     (.normal (.number x.value)) (room n e h) ∧
    ∃ word nan pick, Trace (encode n e le h x) () (word,nan) () ∧
      Stored (update e le x.index word nan) pick h t)

theorem updated_iff : Updated n e le h x t ↔ Applied n e le h x t := by
  constructor
  · rintro (⟨miss,rfl,ran⟩ | ⟨coercion,word,nan,pick,converted,done⟩)
    · exact .missed miss (write_iff.mp ran)
    · obtain ⟨valid,encoded,decoded⟩ := encode_iff.mp converted
      obtain ⟨allowed,stored⟩ := stored_iff.mp done
      exact .stored (cast_iff.mp coercion) valid encoded decoded allowed stored
  · intro ok
    cases ok with
    | missed miss ran => exact .inl ⟨miss,rfl,write_iff.mpr ran⟩
    | stored converted valid encoded decoded allowed stored =>
      exact .inr ⟨cast_iff.mpr converted,_,_,_,encode_iff.mpr ⟨valid,encoded,decoded⟩,
        stored_iff.mpr ⟨allowed,stored⟩⟩

end JsProof.Test262.ResizeFloat
