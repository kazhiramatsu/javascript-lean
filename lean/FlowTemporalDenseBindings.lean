import FlowTemporalDenseSeries
import FlowTemporalMoveDeclare
import FlowCounterActions
import Test262TemporalBoundaryBlock

/-!
Fresh lexical scopes. The executable declaration trace precedes every
initialization. The variable is unreadable before the write, prior names
retain their values, and each constant rejects later assignments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDense
open Objects Objects.Temporal
open GeneratorMeta (V key)
open TemporalMerge (Calendars)
open TemporalBoundary (Host)
open TemporalBoundary.Dense
open Flow (Runs)
variable {S α β : Type} {w t u m : World S} {a b l h : Calendars}
  {i j : ObjectId} {n : Nat} {v : V} {vs : List V} {r : Host}

open TopLevel (Env)
open TemporalBoundary (Bindings Block Init)
open TemporalDay (bound Initialized)
open TemporalMoveComposition (declarations constants_iff)
variable {e f g : Env} {k : Key} {strict : Bool} {xs : Bindings} {target : Object}

def Initialize (strict : Bool) (e : Env) (k : Key) (v : V) (f : Env) : Prop :=
  e.read (.script strict) k = none ∧
  Flow.Counter.Trace (Flow.Counter.edit fun s => s.initialize k v) e () f ∧
  bound f k v ∧ (∀ q x, bound e q x → bound f q x) ∧ f.target = e.target

theorem initialize_iff :
    Initialize strict e k v f ↔ Initialized (.script strict) e k v f := by
  rw [Initialize,Flow.Counter.edit_iff]
  exact ⟨fun ⟨tdz,step,now,keep,tgt⟩ => ⟨tdz,step,now,fun h => keep _ _ h,tgt⟩,
    fun h => ⟨h.tdz,h.init,h.now,fun _ _ => h.keeps,h.target⟩⟩

def InitializeAll (strict : Bool) : Env → Bindings → Env → Prop
  | e,[],g => g = e
  | e,(k,v)::xs,g => ∃ f, Initialize strict e k v f ∧ InitializeAll strict f xs g

theorem initializeAll_iff : InitializeAll strict e xs g ↔ Init strict e xs g := by
  induction xs generalizing e with
  | nil =>
    rw [InitializeAll]
    exact ⟨fun h => by cases h; exact .done,fun h => by cases h; rfl⟩
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    rw [InitializeAll]
    constructor
    · rintro ⟨f,one,rest⟩
      exact .more (initialize_iff.mp one) (ih.mp rest)
    · intro h
      cases h with
      | more one rest => exact ⟨_,initialize_iff.mpr one,ih.mpr rest⟩

def Vars (strict : Bool) (target : Object) (xs : Bindings) (g : Env) : Prop :=
  (∃ e, TemporalPlans.Trace (declarations strict .constant (xs.map Prod.fst)) ⟨target,[]⟩ () e ∧
    InitializeAll strict e xs g) ∧ g.target = target ∧ ∀ k v, (k,v) ∈ xs →
      Flow.Counter.Trace (Flow.Counter.see strict k v) g () g ∧ ∀ x, g.assign (.script strict) k x = none

theorem vars_iff : Vars strict target xs g ↔ Block strict target xs g := by
  constructor
  · rintro ⟨⟨e,decl,finish⟩,tgt,last⟩
    refine ⟨⟨e,constants_iff.mp decl,initializeAll_iff.mp finish⟩,tgt,?_⟩
    intro k v field
    obtain ⟨read,locked⟩ := last k v field
    exact ⟨(Flow.Counter.see_iff.mp read).1,locked⟩
  · rintro ⟨⟨e,decl,finish⟩,tgt,last⟩
    refine ⟨⟨e,constants_iff.mpr decl,initializeAll_iff.mpr finish⟩,tgt,?_⟩
    intro k v field
    obtain ⟨read,locked⟩ := last k v field
    exact ⟨Flow.Counter.see_iff.mpr ⟨read,rfl⟩,locked⟩

end JsProof.Test262.TemporalDense
