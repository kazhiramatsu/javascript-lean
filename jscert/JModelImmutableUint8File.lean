import JModelImmutableUint8Gate
import FlowTypedImmutablePrepare
import FlowTypedImmutableConvert

/-!
One immutable transfer supplies both the nonempty and empty calls.
Each dispatch uses the registered key and arguments. Each comparison
view has its own backing store. Denial preserves the actual bytes and
any client state, including the options access log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableUint8File
open Objects
open Objects.TypedArrays.Immutable (World)
open Test262 Test262.Uint8Immutable
open ByteConversions (Column)
open TypedImmutableGate (slots full)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open ImmutableUint8Gate (call quiet Resume call_iff lift)
open ImmutableTrial (Loaded loaded_iff ValuesOf values_iff Moved moved_iff)

variable {k : Uint8Immutable.Kind} {q : Probe} {le : Bool} {xs : Column} {w : World}
  {b : Nat} {p : Uint8Immutable.Program}

def Refused (k : Uint8Immutable.Kind) (q : Probe) (le : Bool) (xs : Column) (w : World)
    (b : Nat) :=
  (∀ callback : Calls Unit,
    Ends (.action (fun h => Objects.get callback h 3 (Uint8Guard.key k.method.key)
      (.object 3) 2) "look up setter") (dispatch k) (.normal (.object 10)) (dispatch k)) ∧
  (∀ (S A : Type) (resume : Resume S A) (s : S),
    Ends (call k (slots .uint8 xs.length) (.object 3) (k.arguments q.input) resume)
      (w,s) .typeError (w,s)) ∧
  TypedStorage.Indexed (full .uint8 xs.length 1) le w.bytes xs ∧
  ValuesOf .uint8 q.expected xs ∧ (∃ h, Loaded .uint8 le xs b h) ∧
  (full .uint8 xs.length 1).length = some xs.length ∧
  (full .uint8 xs.length b).length = some xs.length

theorem refused (stop : Uint8Immutable.enter (slots .uint8 xs.length) w (.object 3) = .immutable) :
    Refused k q le xs w b ↔ Tested k q le xs w b := by
  constructor
  · rintro ⟨lookup,no,indexed,expected,comparison,lengths⟩
    exact ⟨fun f => get_iff.mpr (ImmutableMachine.action.mp (lookup f)),
      fun S A resume s => call_iff.mp (no S A (lift resume) s),
      fun resume => call_iff.mp (no _ _ (lift resume) []),
      TypedStorage.indexed_iff.mp indexed,values_iff.mp expected,
      (exists_congr fun _ => loaded_iff).mp comparison,lengths⟩
  · intro test
    exact ⟨fun f => ImmutableMachine.action.mpr (get_iff.mp (test.get f)),
      fun _ _ => quiet stop _ _,TypedStorage.indexed_iff.mpr test.contents,
      values_iff.mpr test.expected,(exists_congr fun _ => loaded_iff).mpr test.comparison,test.lengths⟩

def Pair (p : Uint8Immutable.Program) (le : Bool) (xs : Column) (w : World) :=
  ValuesOf .uint8 p.seed xs ∧ Moved .uint8 le xs w ∧
  Refused p.kind p.first le xs w 2 ∧ Refused p.kind p.second le xs w 3

theorem pair_iff : Pair p le xs w ↔ Ran p le xs w := by
  constructor
  · rintro ⟨seed,transfer,left,right⟩
    have prepared := moved_iff.mp transfer
    have stop := Uint8Immutable.blocked prepared
    exact ⟨values_iff.mp seed,prepared,stop,(refused stop).mp left,(refused stop).mp right⟩
  · intro h
    exact ⟨values_iff.mpr h.converted,moved_iff.mpr h.prepared,(refused h.stopped).mpr h.first,
      (refused h.stopped).mpr h.second⟩

def Evidence (p : Uint8Immutable.Program) :=
  legal p = true ∧
  (∀ f : TypedArrayFamily.Features, f.immutable = true → TypedImmutableGate.selected f = [.immutable]) ∧
  ∀ le, ∃ xs w, Pair p le xs w

theorem evidence_iff : Evidence p ↔ Uint8Immutable.Runs p := by
  constructor
  · rintro ⟨shape,selector,endian⟩
    refine ⟨shape,selector,fun l => ?_⟩
    obtain ⟨values,world,run⟩ := endian l
    exact ⟨values,world,pair_iff.mp run⟩
  · intro h
    refine ⟨h.shape,h.selector,fun l => ?_⟩
    obtain ⟨values,world,run⟩ := h.endian l
    exact ⟨values,world,pair_iff.mpr run⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    Uint8Immutable.Pass strict src ↔ Accepted sys s Uint8Immutable.lex
      Uint8Immutable.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,evidence_iff.mpr d⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.ImmutableUint8File
