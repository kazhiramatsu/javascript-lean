import Test262TypedSetContentEffect

/-!
Bind both helper contexts and the fresh typed views. A direct count
uses the same layout as passthrough, even when that inner callback ignores
an immutable helper. A count routed through the unfiltered makeCtorArg
requires a realm where immutable buffers are absent.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetContent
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
open TypedSetTables (Initialized transferred Transferred)
open TypedArrays.Transfer (offset_normal target_live typed_source mismatch)

def Environment (p : Program) (flags : Features) :=
  p.mode = .toBig → flags.immutable = false

theorem mutableOnly {flags : Features} (none : flags.immutable = false) :
    flags.factories = factories .mutable flags := by
  obtain ⟨i,r,b⟩ := flags
  change b = false at none
  subst b
  cases i <;> cases r <;> rfl

structure Visit (p : Program) (e d : Element) (f g : Factory)
    (le : Bool) (src : Bytes) : Prop where
  ready : ∀ cap, TypedSetGate.Lookup (TypedStaticStore.layout 1 d (p.mode.factory g)) cap
  actual : ∃ dst,
    Initialized .factory [zero p.mode.target] d (p.mode.factory g) le dst ∧
    Observed p.value p.mode.target (fresh 1 e f) (record 1 d (p.mode.factory g))
      le (merge src dst) p.mode

variable {p : Program} {flags : Features} {half : Bool} {e d : Element}
  {f g : Factory} {le : Bool} {src : Bytes}

theorem supplied (env : Environment p flags) (hit : g ∈ flags.factories) :
    p.mode.factory g ∈ factories .mutable flags := by
  cases m : p.mode with
  | between | fromBig => exact .head _
  | toBig =>
    rw [mutableOnly (env m)] at hit
    exact hit

theorem larger {k : Family} (hit : e ∈ k.elements half) : e ∈ k.elements true :=
  (k.admitted e true).mpr ⟨((k.admitted e half).mp hit).1,.inl rfl⟩

theorem compatible (ok : verify p = true) (seen : e ∈ p.mode.source.elements half)
    (chosen : d ∈ p.mode.target.elements half) : p.test e d = true :=
  (Values.checked_all _ _).mp ((Values.checked_all _ _).mp (Bool.and_eq_true_iff.mp ok).2
    e (larger seen)) d (larger chosen)

theorem input (ok : verify p = true) (seen : e ∈ p.mode.source.elements half)
    (made : f ∈ factories .mutable flags) (le : Bool) :
    ∃ src, Initialized .factory [p.value] e f le src := by
  have nonempty := p.mode.target.nonempty half
  cases eq : p.mode.target.elements half with
  | nil => exact False.elim (nonempty eq)
  | cons d ds =>
    have first : d ∈ p.mode.target.elements half := by rw [eq];exact .head _
    have cell := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (compatible ok seen first)).1).1
    exact TypedSetTables.initialized (flags:=flags) (Bool.and_eq_true_iff.mp ok).1
      (Bool.and_eq_true_iff.mpr ⟨cell,rfl⟩) made le

theorem one (ok : verify p = true) (env : Environment p flags)
    (seen : e ∈ p.mode.source.elements half) (srcOK : Initialized .factory [p.value] e f le src)
    (chosen : d ∈ p.mode.target.elements half) (hit : g ∈ flags.factories) :
    Visit p e d f g le src := by
  have step := compatible ok seen chosen
  have zeroOK := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp step).1).2
  have supply : TypedSetTables.Supply.support .factory .mutable [zero p.mode.target] = true := by
    cases p.mode <;> rfl
  obtain ⟨dst,init⟩ := TypedSetTables.initialized (flags:=flags) supply
    (Bool.and_eq_true_iff.mpr ⟨zeroOK,rfl⟩) (supplied env hit) le
  exact ⟨fun _ => TypedSetGate.lookup _ _,dst,init,observed step srcOK.exact init.exact⟩
end JsProof.Test262.TypedSetContent
