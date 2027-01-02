import FlowClassCopyRelation

/-! A prefix is indexed by the actual residual program, not just by a
list of requests. A normal response chooses the next program. Either
kind of abrupt response rules out all later requests. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.TransferVM
open Objects (Heap ObjectId Key Descriptor)
open Objects.Assign (Ops Request Event Trace Plan Executes)
open Flow (Runs)
open Flow.Linear (Code machine effect runs_iff sequence fetch insist)
open Flow.PropertyTransfer (Handler Handles Execution execution_iff)
variable {S A B : Type} {ops : Ops S} {port : Handler S} {h u t : Heap S}
  {p q : Plan A} {xs ys : List Event} {e : Event} {out : Objects.Completion A}

inductive Prefix (port : Handler S) : Heap S → Plan A → List Event → Heap S → Plan A → Prop where
  | empty {h : Heap S} {p : Plan A} : Prefix port h p [] h p
  | more {B : Type} {h u t : Heap S} {xs : List Event} {q : Plan A} {r : Request B} {k : B → Plan A} {a : B} :
      Runs machine (port r) h (.normal a) u → Prefix port u (k a) xs t q →
      Prefix port h (.step r k) (r.record (.normal a)::xs) t q

theorem request {r : Request B} {answer : Objects.Completion B} (ok : Handles ops port) :
    Runs machine (port r) h answer t ↔ r.invoke ops h = some (answer,t) := by
  rw [runs_iff,ok]

theorem Prefix.rejoin (ok : Handles ops port) (past : Prefix port h p xs u q)
    (future : Execution port u q ⟨out,t,ys⟩) :
    Execution port h p ⟨out,t,xs ++ ys⟩ := by
  rw [execution_iff ok] at future ⊢
  induction past with
  | empty => exact future
  | more step _ ih => exact .next ((request ok).mp step) (ih future)

theorem Prefix.compose {z : Heap S} {last : Plan A}
    (first : Prefix port h p xs u q) (second : Prefix port u q ys z last) :
    Prefix port h p (xs ++ ys) z last := by
  induction first with
  | empty => exact second
  | more step _ ih => exact .more step (ih second)

def Continue (port : Handler S) (k : B → Plan A) (post : Heap S)
    (reply : Objects.Completion B) (result : Objects.Completion A) (t : Heap S) (tail : List Event) : Prop :=
  match reply with
  | .normal v => Execution port post (k v) ⟨result,t,tail⟩
  | .typeError => result = Objects.Completion.typeError ∧ post = t ∧ tail = []
  | .throwValue e => result = Objects.Completion.throwValue e ∧ post = t ∧ tail = []

theorem continuation (ok : Handles ops port) {r : Request B} {k : B → Plan A} :
    Execution port h (.step r k) ⟨out,t,e::ys⟩ ↔
    ∃ reply post, Runs machine (port r) h reply post ∧ e = r.record reply ∧
      Continue port k post reply out t ys := by
  rw [execution_iff ok]
  constructor
  · intro proof
    cases proof with
    | failed hit => exact ⟨_,_,(request ok).mpr hit,rfl,rfl,rfl,rfl⟩
    | thrown hit => exact ⟨_,_,(request ok).mpr hit,rfl,rfl,rfl,rfl⟩
    | next hit next => exact ⟨_,_,(request ok).mpr hit,rfl,(execution_iff ok).mpr next⟩
  · rintro ⟨reply,post,run,rfl,next⟩
    cases reply with
    | normal a => exact .next ((request ok).mp run) ((execution_iff ok).mp next)
    | typeError =>
      obtain ⟨rfl,rfl,rfl⟩ := next
      exact .failed ((request ok).mp run)
    | throwValue =>
      obtain ⟨rfl,rfl,rfl⟩ := next
      exact .thrown ((request ok).mp run)

end JsProof.JSCert.Registered.TransferVM
