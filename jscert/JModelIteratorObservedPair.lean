import JModelIteratorApplyHelper
import Test262IteratorLive

/-!
Ordinary reads and static property checks agree on present matching data. The latter additionally require a data descriptor, including when the expected value is undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorObserved
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorFrom (ObjectResult)
open Keyed.Constructor (doneKey valueKey)
open IteratorApply (Read read_iff)
open IteratorClosure (on)
variable {v : V} {name : Key} {expected : ObjectResult} {call : Calls Cell}
  {out : Response} {fixed : Bool}
def peek (i : ObjectId) (name : Key) (v : V) : Code Memory Unit :=
  .read fun h => insist (decide (staticRead h i name = some v)) (.done ())

theorem peek_iff :
    Ends (peek i name v) h () t ↔ staticRead h i name = some v ∧ h = t := by
  rw [peek,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,relation,
    Flow.Runs.done_iff,decide_eq_true_iff,and_iff_right rfl]

def Field (fixed : Bool) (call : Calls Cell) (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  if fixed then Ends (peek i k v) h () h else Read call h i k v

theorem data_iff :
    Field true call h i name v ↔ staticRead h i name = some v :=
  peek_iff.trans (and_iff_left rfl)

theorem property_iff : Field false call h i name v ↔
    Get call h i name (.object i) h.nodes.length (.normal v,h) :=
  read_iff

theorem weaken (checked : Field true call h i name v) : Field false call h i name v :=
  property_iff.mpr (IteratorPlan.static_get (data_iff.mp checked) call)

def Fields (fixed : Bool) (h : Memory) (i : ObjectId) (x : ObjectResult) :=
  Field fixed IteratorTrace.call h i doneKey (on x.done) ∧
    Field fixed IteratorTrace.call h i valueKey (.primitive x.value)

theorem result_iff :
    Fields false h i expected ↔
      IteratorLive.Expected (.fields expected) (.normal (.object i),h) := by
  constructor
  · exact fun ⟨done,v⟩ => .fields (property_iff.mp done) (property_iff.mp v)
  · intro ok
    cases ok with
    | fields first last => exact ⟨property_iff.mpr first,property_iff.mpr last⟩

theorem checked :
    Fields true h i expected ↔
      IteratorLive.expect (.fields expected) (.normal (.object i),h) = true := by
  rw [Fields,data_iff,data_iff,IteratorLive.expect,Bool.and_eq_true_iff,decide_eq_true_iff,
    decide_eq_true_iff]

def pair (i : ObjectId) (x : ObjectResult) : Code Memory Unit :=
  (peek i doneKey (on x.done)).bind fun _ => peek i valueKey (.primitive x.value)

theorem pair_iff :
    Ends (pair i expected) h () t ↔ Fields true h i expected ∧ h = t := by
  rw [pair,AsyncMachine.bind]
  constructor
  · rintro ⟨_,_,first,second⟩
    cases (peek_iff.mp first).2
    obtain ⟨got,rfl⟩ := peek_iff.mp second
    exact ⟨⟨first,data_iff.mpr got⟩,rfl⟩
  · rintro ⟨⟨first,second⟩,rfl⟩
    exact ⟨(),h,first,second⟩

theorem fields (ok : Fields true h i expected) : Fields false h i expected :=
  ⟨weaken ok.1,weaken ok.2⟩

namespace Missing

def box : Memory :=
  ⟨[{properties := [(doneKey,.fresh (on true))]}],⟨.suspendedStart,{}⟩⟩

theorem ordinary : Fields false box 0 ⟨true,.undef⟩ :=
  ⟨property_iff.mpr (Objects.get_iff.mpr rfl),property_iff.mpr (Objects.get_iff.mpr rfl)⟩

theorem missing : ¬ Fields true box 0 ⟨true,.undef⟩ := by
  intro ok
  have hit : none = some (.undef : V) := data_iff.mp ok.2
  cases hit

end Missing

end JsProof.JSCert.Registered.IteratorObserved
