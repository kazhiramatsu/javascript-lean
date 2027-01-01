import FlowTemporalWrongDisplay
import FlowTemporalNumericBudget

/-!
Resolve the tested method, enter the concrete call and classify the
actual failure. Allocate the corresponding error in the invoking realm
before testing the expected exception class. For calls with options
the display computation precedes method resolution.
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


open TemporalInvalidComposition (catchRange catch_iff)
open TemporalTypes (errors Caught)

def resolve (strict : Bool) (r : Realm) (s : Site) (route : Route) : Code S Unit :=
  seq (TemporalWorld.path strict {} r.root r.fn s.target) <|
    seq (ensure (r.calls r.fn)) (ensure (decide (TemporalNumeric.route s = some route)))

theorem resolve_iff :
    Runs sys (resolve strict r s route) w () t ↔ Resolved strict r s route w ∧ w = t := by
  rw [resolve,TemporalWorld.path_step,test_step,ensure_iff,decide_eq_true_eq,Resolved]
  exact ⟨fun ⟨a,b,c,eq⟩ => ⟨⟨a,b,c⟩,eq⟩,fun ⟨⟨a,b,c⟩,eq⟩ => ⟨a,b,c,eq⟩⟩

def initial (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalWrong.Program) :
    Code S Unit :=
  if p.initial then
    seq (resolve strict r p.site p.path) <|
      seq (ensure (decide (p.site.op = .fromString))) <|
        seq (TemporalNumericComposition.reject p.path .undef) (catchRange (errors r e .type))
  else .done ()

theorem initial_iff : Runs sys (initial strict r e p) w () t ↔ Initial strict r e p w t := by
  rw [initial,Initial]
  split
  · rw [unit_step resolve_iff,test_step,decide_eq_true_eq,
      unit_step TemporalNumericComposition.reject_iff,catch_iff]
  · exact ⟨(fun h => by cases h; rfl),fun eq => by cases eq; exact .done⟩

def throwing (r : Realm) (e : TypeErrorInfo) (route : Route) (opt v : V)
    (fault : Fault) : Code S Unit :=
  (classify route opt v).bind fun actual =>
    seq (catchRange (errors r e actual)) (ensure (decide (actual = fault)))

theorem throwing_iff :
    Runs sys (throwing r e route opt v fault) w () t ↔
    Failure w route opt v fault ∧ Caught r e w t fault := by
  rw [throwing,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,bad,after⟩
    obtain ⟨err,rfl⟩ := classify_iff.mp bad
    obtain ⟨_,caught,checked⟩ := seq_iff.mp after
    obtain ⟨eq,rfl⟩ := ensure_iff.mp checked
    cases of_decide_eq_true eq
    exact ⟨err,catch_iff.mp caught⟩
  · rintro ⟨err,caught⟩
    exact ⟨_,_,classify_iff.mpr ⟨err,rfl⟩,seq_iff.mpr
      ⟨_,catch_iff.mpr caught,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩

theorem wrong_fault {other : Fault} (error : Failure w route opt v other)
    (different : other ≠ fault) : ¬ Trace (throwing r e route opt v fault) w () t :=
  fun run => different (fault_unique error (throwing_iff.mp (TemporalWorld.trace_iff.mp run)).1)

def call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalWrong.Program)
    (i : ObjectId) (dynamic : Bool) (v : V) (a : Attempt) : Code S Unit :=
  seq (resolve strict r p.site p.path) <|
    seq (TemporalNumericComposition.entry r p.site i v a)
      (throwing r e p.path .undef v (expected dynamic v))

theorem call_iff : Runs sys (call strict r e p i dynamic v a) w () t ↔
    Call strict r e p i dynamic v a w t := by
  rw [call,unit_step resolve_iff,seq_iff,Call]
  exact and_congr Iff.rfl (exists_congr fun _ =>
    and_congr TemporalNumericComposition.entry_iff throwing_iff)

def optionCall (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalWrong.Program)
    (fn : ObjectId) (dynamic : Bool) (v opt : V) : Code S Unit :=
  seq (message fn opt) <| seq (resolve strict r p.site p.path) <|
    seq (ensure (decide (p.site.op = .fromString)))
      (throwing r e p.path opt v (expected dynamic v))

theorem option_iff :
    Runs sys (optionCall strict r e p fn dynamic v opt) w () t ↔
      WithOption strict r e p fn dynamic v opt w t := by
  rw [optionCall,unit_step message_iff,unit_step resolve_iff,test_step,decide_eq_true_eq,
    throwing_iff,WithOption]

end JsProof.Test262.TemporalWrongComposition
