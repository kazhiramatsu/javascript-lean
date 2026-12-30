import Test262AnnexDateExecution
import Test262DateFailureStop
import ObjectStringConversion
import Test262SymbolPool

/-! Two different failures of ToNumber. The abrupt valueOf delivers
the very object thrown by the function, whereas Symbol conversion
raises the realm's intrinsic TypeError. The date slot survives both failures. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.AnnexDateThrow
open AnnexDate
open Objects Objects.Dates
open GeneratorMeta (V key str num ascii)
open IntrinsicOwn (Reads HasSlot)
open TemporalBuiltin (ValueSlot)
open DateRealm (Holds Created)
open DateFailure (Available Harness)
open DateHook (Hook Clean)

def localSymbol (s : Values.Text) : Symbols.Cell := .localId 0 (some s)

structure Allocated (s : Values.Text) (pool : Symbols.Pool)
    (sym : SymbolId) (after : Symbols.Pool) : Prop where
  step : Symbols.reserve (localSymbol s) pool = (sym,after)
  fresh : Symbols.atId sym pool = none
  found : Symbols.atId sym after = some (localSymbol s)
  anonymous : Symbols.keyFor after sym = none

theorem allocated (s : Values.Text) (pool : Symbols.Pool)
    (free : Symbols.find (localSymbol s) pool = none) :
    Allocated s pool (Symbols.next pool) (localSymbol s :: pool) := by
  have lookup : Symbols.atId (Symbols.next pool) (localSymbol s :: pool) =
      some (localSymbol s) := by rw [Symbols.atId,ite_eq_left rfl]
  refine ⟨by rw [Symbols.reserve,free],?_,lookup,?_⟩
  · cases h : Symbols.atId (Symbols.next pool) pool with
    | none => rfl
    | some x => exact False.elim ((Nat.lt_irrefl _) (Symbols.id_limits h).2)
  · rw [Symbols.keyFor,lookup];rfl

def coerce (h : Harness) (j : ObjectId) (other : Coerce Nat) : Coerce Nat
  | .symbol _,w => some (.typeError,w)
  | v,w => DateFailure.coercion h j other v w

variable {w : World Nat} {i f j : ObjectId} {e : Epoch} {h : Harness}

structure Raised (h : Harness) (w : World Nat) (i j f : ObjectId) (t : World Nat) : Prop where
  path : Invoked .writeYear w i
  reason : DateFailure.Raises h w j f t
  action : ∀ other, LegacyYear.Action (coerce h j other) w (.object i) [.object j]
    (.throwValue (DateFailure.exception w)) t
  caught : DateFailure.Caught h w t (DateFailure.exception w)
  retained : w.extendsHeap t

theorem raised (pre : Ready w) (obj : Holds table.realm w i e)
    (live : Available h w) (hook : Hook table w j f) :
    Raised h w i j f (DateFailure.raised h w) := by
  obtain ⟨caught,ext⟩ := DateFailure.caught live
  refine ⟨pre.invoked obj .writeYear,DateFailure.raises hook h,?_,caught,ext⟩
  intro other
  apply LegacyYear.abrupt obj.slot
  change (if j = j then some _ else other _ _) = _
  rw [ite_eq_left rfl]

structure Denied (h : Harness) (w : World Nat) (i j : ObjectId) (s : SymbolId)
    (t : World Nat) : Prop where
  path : Invoked .writeYear w i
  primitive : ∀ codec : Strings.Codec, codec.asNumber (.symbol s) = some .typeError
  action : ∀ other, LegacyYear.Action (coerce h j other) w (.object i) [.symbol s]
    .typeError w
  caught : DateRealm.Caught table.realm w t
  retained : w.extendsHeap t

theorem denied (h : Harness) (j : ObjectId) (s : SymbolId)
    (pre : Ready w) (obj : Holds table.realm w i e) :
    ∃ t, Denied h w i j s t := by
  obtain ⟨t,caught,ext⟩ := DateRealm.caught pre.base.base
  exact ⟨t,pre.invoked obj .writeYear,fun _ => rfl,
    fun _ => LegacyYear.typeError obj.slot rfl,caught,ext⟩

end JsProof.Test262.AnnexDateThrow
