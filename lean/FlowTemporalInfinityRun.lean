import FlowTemporalInfinityLoops
import FlowTemporalInfinitySetup
import FlowTemporalInfinityLegacy

/-!
Compose the setup and the three nested traversals. Restoring a precise
execution uses the original per-trial prefix, then replays the observer
and the exception with all the protected fields present.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

def compile (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId)
    (p : TemporalInfinity.Program) : Code S Unit :=
  (prepare r p).bind fun ids => both strict r sym p ids.1 ids.2

def Executes (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId)
    (p : TemporalInfinity.Program) (w t : World S) : Prop :=
  Trace (compile strict r sym p) w () t

theorem executes_iff : Executes strict r sym p w t ↔
    ∃ i j u, Setup r p w i j u ∧ ForEach r signValue (FixedKeys strict r sym p i j) signs u t := by
  rw [Executes,trace_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨i,j⟩,_,start,done⟩
    exact ⟨i,j,_,prepare_iff.mp start,both_iff.mp done⟩
  · rintro ⟨i,j,_,start,done⟩
    exact ⟨(i,j),_,prepare_iff.mpr start,both_iff.mpr done⟩

theorem preserves (ok : Executes strict r sym p w t) :
    w.extendsHeap t ∧ t.symbol = w.symbol := by
  obtain ⟨_,_,_,start,done⟩ := executes_iff.mp ok
  obtain ⟨wu,first⟩ := prepare_state start
  obtain ⟨_,ut,last⟩ := both_refine done
  exact ⟨World.append wu ut,last.trans first⟩

theorem unique (one : Executes strict r sym p w t) (two : Executes strict r sym p w u) : t = u :=
  (TemporalWorld.unique one two).2

theorem original (init : Initial r sym p w) (checked : Checked p)
    (ran : Executes strict r sym p w t) : Executed strict r sym p w t := by
  obtain ⟨_,_,_,start,done⟩ := executes_iff.mp ran
  exact ⟨_,_,_,start,context init checked start,(both_refine done).1,(preserves ran).1⟩

theorem key_runs (strict : Bool) (ok : Checked p) (ctx : Context r sym p i j w) :
    Along (FixedKeys strict r sym p i j) signs w := by
  have size := of_decide_eq_true ok.bounded
  intro sign _ u wu
  apply loop _ _ _ _ size.1
  intro k mem z uz
  apply loop _ _ _ _ size.2.1
  intro x _ y zy
  apply sequenceAt _ 0
  intro a member d yd
  have h := ctx.preserved (World.append wu (World.append uz (World.append zy yd)))
  obtain ⟨_,raw,_⟩ := attempt strict h ok sign mem x member
  exact restore_trial h.live raw

theorem restore (ok : Checked p) (old : Executed strict r sym p w t) :
    ∃ u, Executes strict r sym p w u := by
  obtain ⟨_,_,_,made,ctx,_⟩ := old
  obtain ⟨_,done,_⟩ := loop r true signValue (key_runs strict ok ctx) (by decide)
  exact ⟨_,executes_iff.mpr ⟨_,_,_,made,done⟩⟩

theorem execution_exists_iff (init : Initial r sym p w) (ok : Checked p) :
    (∃ t, Executes strict r sym p w t) ↔ ∃ t, Executed strict r sym p w t :=
  ⟨fun ⟨_,h⟩ => ⟨_,original init ok h⟩,fun ⟨_,h⟩ => restore ok h⟩

theorem strict_refinement (init : Initial r sym p w) (ok : Checked p)
    (ran : Executes strict r sym p w t) :
    ∃ u, Executed strict r sym p w u ∧ u.heap = t.heap ∧ u.internal = t.internal ∧
      u.symbol ≠ t.symbol ∧ ¬ Executes strict r sym p w u :=
  ⟨_,legacy_retag ok (original init ok ran) (t.symbol+1),rfl,rfl,Nat.succ_ne_self _,
    fun bad => retag_distinct t (unique bad ran)⟩

end JsProof.Test262.TemporalInfinityComposition
