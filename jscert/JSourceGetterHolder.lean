import JSourceGetterThrow
import JSourceReadStore
import JPreservationWithLayout

/-! Allocate an ordinary object, then install one checked descriptor.
    The heap is built from JSCert operations. No assumption about the
    result of a subsequent Get is needed. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}
variable {g setter : Option Nat} {receiver : E .t_value} {fn : E .t_object_loc}


def Accessor.label := units [79,98,106,101,99,116]
def Accessor.blank : Object := { prototype := some 61 }

theorem Accessor.beginning : WithStmt.Prepared initial 1 :=
  ⟨initial_state,allocation_start⟩

def Accessor.empty : E .t_state :=
  ⟨_,Accessor.beginning.typed (show Has .t_state initial from
    (show F.state_initial_0.val = initial from by rfl') ▸ F.state_initial_0.property)⟩

theorem Accessor.allocated :
    HeapReplay.Ready Accessor.empty (addressOf 65537) Accessor.blank Accessor.label nilV := by
  exact ⟨Accessor.beginning.final.clean,by change 0 < 3; decide,
    by simp [addressOf,loc,T.ok],Accessor.beginning.read,
    (WithStmt.shape_fresh initial_state allocation_start).live.clean⟩

def Accessor.table (word : Text) (desc : Descriptor) :=
  Accessor.blank.put (.string word) desc

def Accessor.recordAt (word : Text) (desc : Descriptor) :=
  record (Accessor.table word desc) Accessor.label nilV

def Accessor.holder (valid : Text.Valid word) (desc : Descriptor) :=
  Accessor.allocated.put valid desc

theorem Accessor.installed (valid : Text.Valid word) (desc : Descriptor) :
    (Accessor.holder valid desc).val = insertObject initial 1 (Accessor.recordAt word desc) :=
  StringGet.overwrite WithStmt.shape _

theorem Accessor.live (live : LiveDescriptor initial desc) (word : Text) :
    LiveObject initial (Accessor.table word desc) := by
  have unique : Accessor.blank.Unique := List.nodup_nil
  refine ⟨unique.put _ _,?_,?_⟩
  · intro j h
    have eq : (61 : Nat) = j := Option.some.inj h
    subst j
    exact initial_state.builtin (by decide)
  · intro k attr here
    by_cases eq : k = .string word
    · subst k
      rw [Accessor.table,Object.own_put] at here
      exact Option.some.inj here ▸ live
    rw [Accessor.table,Object.own_put_other _ eq] at here
    cases here

theorem Accessor.fresh (live : LiveDescriptor initial desc) (word : Text) :
    Fresh initial (Accessor.recordAt word desc) := by
  refine ⟨⟨_,_,_,rfl,by simp [Accessor.label,units,T.ok],by simp [nilV,atom,T.ok]⟩,
    ?_,List.nodup_nil,(by intro _ mem; cases mem),⟨[79,98,106,101,99,116],rfl⟩,
    .inr ⟨61,rfl,initial_ends (by decide)⟩,.inl rfl⟩
  simp [Accessor.recordAt,record,Accessor.label,units,nilV,atom,Linked,LinkedAll,LiveValue,
    Accessor.live live word]

theorem Accessor.prepared (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    WithStmt.Prepared (Accessor.holder valid desc).val 2 := by
  rw [Accessor.installed]
  exact ⟨initial_state.insert_object allocation_start (Accessor.fresh live word),
    allocation_start.object_step _⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.beginning
#print axioms JsProof.JSCert.Source.Accessor.allocated
#print axioms JsProof.JSCert.Source.Accessor.installed
#print axioms JsProof.JSCert.Source.Accessor.live
#print axioms JsProof.JSCert.Source.Accessor.fresh
#print axioms JsProof.JSCert.Source.Accessor.prepared
