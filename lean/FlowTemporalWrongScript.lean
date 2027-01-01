import FlowTemporalWrongTable

/-!
The initial receiver is shared by both tables. Each trace starts at the
supplied world and uses only the program, strictness, and intrinsic IDs.
No candidate result or witness for an old execution enters the plans.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalFutureComposition (Growth add exception unchanged)
open TemporalInvalidComposition (setup setup_iff)
open TemporalNumericComposition (prepareCost setup_growth)

theorem initial_growth (ok : Initial strict r e p w t) :
    Growth w t (if p.initial then 1 else 0) 0 := by
  unfold Initial at ok
  split at ok
  · next enabled => rw [ite_eq_left enabled]; exact exception ok.2.2.2
  · next disabled => rw [ite_eq_right disabled,ok]; exact unchanged _

def program (strict : Bool) (r : Realm) (e : TypeErrorInfo)
    (p : TemporalWrong.Program) (fn : ObjectId) : Code S Unit :=
  (setup r p.binding).bind fun i =>
    seq (initial strict r e p) (seq (table strict r e p i fn true p.first)
      (table strict r e p i fn false p.second))

theorem executed_iff :
    Trace (program strict r e p fn) w () t ↔ Executed strict r e p fn w t := by
  rw [TemporalWorld.trace_iff,program,Runs.bind_iff,Executed]
  refine exists_congr fun i => exists_congr fun a => ?_
  rw [setup_iff,seq_iff]
  constructor
  · rintro ⟨made,u,start,rest⟩
    obtain ⟨y,left,right⟩ := seq_iff.mp rest
    have first := table_iff.mp left
    have second := table_iff.mp right
    have init := initial_iff.mp start
    have all := add (add (add (setup_growth made) (initial_growth init))
      (table_growth first)) (table_growth second)
    exact ⟨u,y,made,init,first,second,all.extendsHeap⟩
  · rintro ⟨u,y,made,init,first,second,_⟩
    exact ⟨made,u,initial_iff.mpr init,seq_iff.mpr
      ⟨y,table_iff.mpr first,table_iff.mpr second⟩⟩

def objectCount (p : TemporalWrong.Program) :=
  prepareCost p.binding + (if p.initial then 1 else 0) + tableCount p.first + tableCount p.second

def symbolCount (p : TemporalWrong.Program) :=
  rowSymbols p.first.rows + rowSymbols p.second.rows

theorem growth (run : Trace (program strict r e p fn) w () t) :
    Growth w t (objectCount p) (symbolCount p) := by
  obtain ⟨i,a,u,y,made,init,first,second,_⟩ := executed_iff.mp run
  have all := add (add (add (setup_growth made) (initial_growth init))
    (table_growth first)) (table_growth second)
  rw [Nat.zero_add] at all
  exact all

theorem unique (one : Executed strict r e p fn w u) (two : Executed strict r e p fn w t) :
    u = t :=
  (TemporalWorld.unique (executed_iff.mpr one) (executed_iff.mpr two)).2

end JsProof.Test262.TemporalWrongComposition
