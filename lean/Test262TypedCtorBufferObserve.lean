import Test262TypedCtorBufferConversion
import Test262TypedCtorNewObserve
import Test262TypedCtorProtoRealm

/-!
View-local addresses project to a common backing id. No assertion
compares two view identities. Receiver validation, the inherited
accessors, ordinary constructor lookup and prototype are recovered
from the very witness produced by InitializeTypedArrayFromArrayBuffer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

open TypedArrays.Region (run run_iff Valid)
open TypedArrays.Entry (Enter)
open TypedCtorNew (Projected Access)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number)

def Name.cause : Name → Error
  | .typeError => .typeError
  | .rangeError => .rangeError
  | .testError => .thrown Coercion.exception

def Claim.accepts : Claim → Except Fault Witness → Bool
  | .rejects n,.error f => decide (f.error = n.cause)
  | .length n,.ok w => decide (w.length = some n)
  | .offset x,.ok w => decide (Number.ofNat w.byteOffset = x)
  | .buffer,.ok _ => true
  | _,_ => false

structure Reads (e : Element) (w : Witness) (l : Layout) (n : Nat) : Prop where
  kind : l.kind = e
  same : l.record (.live n) = w
  live : TypedArrays.validate (l.store (.live n)).slots (l.store (.live n)).load target =
    .normal w
  buffer : Access l n .buffer (.object bufferId)
  length : Access l n .length (number (w.length.getD 0))
  offset : Access l n .byteOffset (number w.byteOffset)
  prototype : ∀ le mem, Projected e ⟨w,le,mem⟩

theorem getters (l : Layout) (n : Nat) (fits : l.view.Fits n) :
    Reads l.kind (l.record (.live n)) l n := by
  obtain ⟨len,buf⟩ := TypedCtorNew.lengths l n
  have offset : enter (l.store (.live n)) target [] Getter.byteOffset.entry.route =
      some (.returned (number (l.record (.live n)).byteOffset)) := rfl
  exact ⟨rfl,rfl,TypedArrayStates.live fits,buf,len,
    TypedArrayStates.inherited_getter (g:=.byteOffset) offset,
    fun _ _ => TypedCtorNew.projected _ _ rfl⟩

def Observable (e : Element) (s : State) (w : Witness) :=
  w.view.buffer = bufferId ∧ ∃ n l, s.cap = .live n ∧ Reads e w l n

theorem observable {e : Element} {c : Call} {b : Backing} {s u w}
    (made : Constructed (c.input e b) targetId s (.ok w,u)) : Observable e u w := by
  have ok := made.valid
  obtain ⟨n,cap,fits⟩ := ok.live
  have id : w.id = targetId := ok.identity
  have kind : w.view.element = e := ok.kind
  have buffer : w.view.buffer = bufferId := ok.backing
  have live := ok.capacity.trans cap
  let l : Layout := ⟨e,w.view.offset,w.view.fixed⟩
  have shape : l.view = w.view := by
    dsimp only [l,Layout.view]
    rw [← kind,← buffer]
  have ready : l.view.Fits n := by rw [shape];exact fits
  have eq : l.record (.live n) = w := by
    rw [Layout.record,shape,← live,← id]
  refine ⟨buffer,n,l,cap,?_⟩
  rw [← eq]
  exact getters l n ready

def Satisfied (e : Element) (s : State) : Claim → Except Fault Witness → Prop
  | .rejects n,.error f => f.error = n.cause
  | .length n,.ok w => w.length = some n ∧ Observable e s w
  | .offset x,.ok w => Number.ofNat w.byteOffset = x ∧ Observable e s w
  | .buffer,.ok w => Observable e s w
  | _,_ => False

theorem accepts_iff {e c b s out u} {q : Claim}
    (made : Constructed (Call.input c e b) targetId s (out,u)) :
    q.accepts out = true ↔ Satisfied e u q out := by
  cases out with
  | error f =>
    cases q with
    | rejects => exact decide_eq_true_iff
    | _ => exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
  | ok w =>
    have seen := observable made
    cases q with
    | rejects => exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
    | length | offset =>
      exact ⟨fun h => ⟨of_decide_eq_true h,seen⟩,fun h => decide_eq_true h.1⟩
    | buffer => exact ⟨fun _ => seen,fun _ => rfl⟩

theorem same_backing {e s t w v} (a : Observable e s w) (b : Observable e t v) :
    w.view.buffer = v.view.buffer := a.1.trans b.1.symm
end JsProof.Test262.TypedCtorBuffer
