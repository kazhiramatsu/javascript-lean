import FlowTemporalInfinityReach
import FlowTemporalInfinityNumber

/-!
A precise trial is an original call whose post-conversion world is
fixed by the observed primitive conversion. This refinement is exactly
equivalent to the plan, for arbitrary start and end worlds.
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

open TemporalInvalidComposition (catch_iff)

def Precise (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId) (p : TemporalInfinity.Program)
    (i j : ObjectId) (k : Part) (sign : Sign) (opt : Option Text) (a : Trial) (w t : World S) : Prop :=
  ∃ u z y v b more, Call strict r sym p i j k sign opt a w u z y (after y a.observed) t
    v b more (expected k a.observed)

def trial (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId) (p : TemporalInfinity.Program)
    (i j : ObjectId) (k : Part) (sign : Sign) (opt : Option Text) (a : Trial) : Code S Unit :=
  .read fun w =>
    (reach strict r sym p i j k sign opt a).bind fun v =>
    (toNumber (sensor r sym k sign w) v).bind fun result =>
      requireRange r sign (expected k a.observed) result

theorem reached_of_call
    (c : Call strict r sym p i j k sign opt a w u z y d t v b more (expected k a.observed)) :
    Reached strict r sym p i j k sign opt a w u z y v b more :=
  ⟨c.probe,c.resolves,c.callable,c.member,c.evaluates,c.enters,c.first,c.reads⟩

theorem trial_iff : Runs sys (trial strict r sym p i j k sign opt a) w () t ↔
    Precise strict r sym p i j k sign opt a w t := by
  rw [trial,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨v,y,first,last⟩
    obtain ⟨u,z,b,more,h⟩ := reach_iff.mp first
    obtain ⟨_,_,made,check⟩ := Runs.bind_iff.mp last
    obtain ⟨unique,ok⟩ := numeric (sys := sys) h.probe (reached_state h).1
    obtain ⟨rfl,rfl⟩ := TemporalWorld.deterministic unique made
    exact ⟨u,z,y,v,b,more,h.probe,h.resolves,h.callable,h.member,h.evaluates,h.enters,h.first,h.reads,
      ok,abrupt _ _ _,range_iff.mp check⟩
  · rintro ⟨u,z,y,v,b,more,h⟩
    have pre := reached_of_call h
    have hit := (numeric (sys := sys) pre.probe (reached_state pre).1).1
    exact ⟨v,y,reach_iff.mpr ⟨u,z,b,more,pre⟩,Runs.bind hit (range_iff.mpr h.caught)⟩

theorem trial_trace : Trace (trial strict r sym p i j k sign opt a) w () t ↔
    Precise strict r sym p i j k sign opt a w t := trace_iff.trans trial_iff

theorem erase_trial (ok : Precise strict r sym p i j k sign opt a w t) :
    Attempt strict r sym p i j k sign opt a w t := by
  obtain ⟨_,_,_,_,_,_,call⟩ := ok
  exact ⟨_,_,_,_,_,_,_,call⟩

theorem trial_state (ok : Precise strict r sym p i j k sign opt a w t) :
    w.extendsHeap t ∧ t.symbol = w.symbol := by
  obtain ⟨_,_,_,_,_,_,h⟩ := ok
  obtain ⟨_,wy,sym⟩ := reached_state (reached_of_call h)
  obtain ⟨_,raised,_⟩ := h.caught
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  obtain ⟨yd,same⟩ := after_preserves _ a.observed
  exact ⟨World.append wy (World.append yd (World.push_preserves _ _ _)),same.trans sym⟩

end JsProof.Test262.TemporalInfinityComposition
