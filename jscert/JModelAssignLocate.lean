import JModelAssignPrefix

/-! Locate the request at any list position, including duplicate events.
The prefix carries the continuation chosen by each earlier response.
The converse reconstructs a full execution in that same order. -/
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

def At (port : Handler S) (h : Heap S) (p : Plan A) (xs : List Event) (e : Event)
    (ys : List Event) (out : Objects.Completion A) (t : Heap S) :=
  ∃ (B : Type) (r : Request B) (k : B → Plan A) (live : Heap S) (reply : Objects.Completion B) (post : Heap S),
    Prefix port h p xs live (.step r k) ∧ Runs machine (port r) live reply post ∧
      e = r.record reply ∧ Continue port k post reply out t ys

theorem locate (ok : Handles ops port) :
    Execution port h p ⟨out,t,xs ++ e :: ys⟩ ↔ At port h p xs e ys out t := by
  constructor
  · intro done
    induction xs generalizing h p with
    | nil =>
      cases p with
      | done | typeError => rw [execution_iff ok] at done; cases done
      | step r k =>
        obtain ⟨reply,post,hit,eq,last⟩ := (continuation ok).mp done
        exact ⟨_,_,_,_,_,_,.empty,hit,eq,last⟩
    | cons ev prior ih =>
      rw [List.cons_append] at done
      cases p with
      | done | typeError => rw [execution_iff ok] at done; cases done
      | step r k =>
        obtain ⟨reply,post,hit,rfl,last⟩ := (continuation ok).mp done
        cases reply with
        | typeError | throwValue =>
          obtain ⟨_,_,bad⟩ := last
          cases prior <;> cases bad
        | normal a =>
          obtain ⟨B,r',k',live,answer,after,past,ran,eq,tail⟩ := ih (h:=post) (p:=k a) last
          exact ⟨B,r',k',live,answer,after,.more hit past,ran,eq,tail⟩
  · rintro ⟨B,r,k,live,reply,post,past,run,eq,tail⟩
    exact past.rejoin ok ((continuation ok).mpr ⟨_,_,run,eq,tail⟩)

theorem write {i : ObjectId} {k : Key} {x : Objects.Value} {reply : Objects.Completion Bool} :
    At port h p xs (.write i k x reply) ys out t ↔
      ∃ live post k', Prefix port h p xs live (.step (.write i k x) k') ∧
        Runs machine (port (.write i k x)) live reply post ∧ Continue port k' post reply out t ys := by
  constructor
  · rintro ⟨B,r,k',live,result,post,past,step,eq,rest⟩
    cases r <;> cases eq
    exact ⟨_,_,_,past,step,rest⟩
  · rintro ⟨_,_,_,past,step,rest⟩
    exact ⟨_,_,_,_,_,_,past,step,rfl,rest⟩

theorem stopped {i : ObjectId} {k : Key} {x error : Objects.Value}
    (ok : Handles ops port)
    (run : Execution port h p ⟨out,t,xs ++ .write i k x (.throwValue error) :: ys⟩) :
    ∃ live k', Prefix port h p xs live (.step (.write i k x) k') ∧
      Runs machine (port (.write i k x)) live (.throwValue error) t ∧
      out = .throwValue error ∧ ys = [] := by
  obtain ⟨live,post,k',before,hit,err,rfl,rfl⟩ := write.mp ((locate ok).mp run)
  exact ⟨_,_,before,hit,err,rfl⟩

end JsProof.JSCert.Registered.TransferVM
