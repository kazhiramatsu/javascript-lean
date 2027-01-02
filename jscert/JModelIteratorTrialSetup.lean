import JModelIteratorTrialHooks
import JModelIteratorClassFieldMethod

/-!
A shared receiver is created once before enumeration. A nonshared receiver is created per trial. Keep both the source boundary and the precise executable allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrial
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
open IteratorClosure (Field closedKey on inspect)
open IteratorConsumerVM (static_prototype)
open IteratorLimits (construct construct_eq)
variable {f : Option Field} {c j : ObjectId} {call : Calls Cell} {v : V} {b : Option Bool}
open IteratorLazy (Source Trial Failure)
open IteratorClassFields (Plain static_iff field_iff)
open IteratorPlan (Apply)
open IteratorProxyValue (customId)
variable {field : Field} {code : Failure} {source : Source} {q : Trial} {a : Apply}
  {items : List Apply} {u z : Memory}
open IteratorClassFields (create declare create_eq declare_eq)
variable {shared : Bool}

def setup (f : Option Field) (shared : Bool) : Code Memory Source :=
  (declare f).bind fun c =>
    if shared then (create c f).bind fun i => .done ⟨c,some i⟩
    else .done ⟨c,none⟩

theorem setup_eq (f : Option Field) (shared : Bool) (h : Memory) :
    effect (setup f shared) h = IteratorLazy.setup h f shared := by
  rw [setup,sequence,declare_eq,IteratorLazy.setup]
  apply continue_eq
  rintro ⟨c,t⟩
  cases shared with
  | false => rfl
  | true =>
    dsimp only [Bool.true_eq,ite_true]
    rw [ite_eq_left rfl,ite_eq_left rfl,sequence,create_eq]
    apply continue_eq
    rintro ⟨_,_⟩
    rfl

def Ready (h : Memory) (f : Option Field) (shared : Bool) (s : Source) (u : Memory) :=
  ∃ t, Ends (declare f) h s.cls t ∧
    if shared then ∃ i, s.shared = some i ∧ IteratorClassFields.Boundary t s.cls f i u
    else s.shared = none ∧ u = t

theorem ready_iff :
    Ready h f shared source t ↔ IteratorLazy.Ready h f shared source t := by
  refine exists_congr fun _ => and_congr IteratorClassFields.declared ?_
  cases shared with
  | false => rfl
  | true => exact exists_congr fun _ => and_congr Iff.rfl IteratorClassFields.boundary_iff

def receiver (source : Source) (f : Option Field) : Code Memory ObjectId :=
  match source.shared with
  | some i => .done i
  | none => create source.cls f

theorem receiver_eq (src : Source) (f : Option Field) (h : Memory) :
    effect (receiver src f) h = IteratorLazy.receiver h f src := by
  rw [receiver,IteratorLazy.receiver]
  cases src.shared with
  | some _ => rfl
  | none => exact create_eq _ _ _

def Received (h : Memory) (f : Option Field) (source : Source) (i : ObjectId) (t : Memory) :=
  match source.shared with
  | some j => i = j ∧ t = h
  | none => IteratorClassFields.Boundary h source.cls f i t

theorem received_iff :
    Received h f source i t ↔ IteratorLazy.Received h f source i t := by
  rw [Received,IteratorLazy.Received]
  cases source.shared with
  | some _ => rfl
  | none => exact IteratorClassFields.boundary_iff

theorem provision (ran : Ends (receiver source f) h i t) : Received h f source i t := by
  rw [relation,Flow.Linear.runs_iff,receiver_eq] at ran
  exact received_iff.mpr (IteratorLazy.received ran)

end JsProof.JSCert.Registered.IteratorTrial
