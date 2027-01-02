import JModelAssignStrict

/-! Identify the exact own-descriptor and Get requests immediately
before each write. The witnesses use three live heaps, so a descriptor
trap or getter may change the next operation's input. -/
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

open Objects.Assign (program)

theorem Prefix.bisect (past : Prefix port h p (xs ++ ys) t q) :
    ∃ u mid, Prefix port h p xs u mid ∧ Prefix port u mid ys t q := by
  induction xs generalizing h p with
  | nil => exact ⟨_,_,.empty,past⟩
  | cons e xs ih =>
    rw [List.cons_append] at past
    cases past with
    | more first rest =>
      obtain ⟨u,mid,left,right⟩ := ih rest
      exact ⟨_,_,.more first left,right⟩

theorem Prefix.start (past : Prefix port h p (e :: xs) t q) :
    ∃ (B : Type) (r : Request B) (k : B → Plan A) (x : B) (u : Heap S),
      p = .step r k ∧ e = r.record (.normal x) ∧
      Runs machine (port r) h (.normal x) u ∧ Prefix port u (k x) xs t q := by
  cases past with
  | more head tail => exact ⟨_,_,_,_,_,rfl,rfl,head,tail⟩

theorem Prefix.stationary (past : Prefix port h p [] t q) : h = t := by
  cases past
  rfl

theorem inputs {i k d v}
    (past : Prefix port h p [.own i k (.normal d),.read i k (.normal v)] t q) :
    ∃ u, Runs machine (port (.own i k)) h (.normal d) u ∧
      Runs machine (port (.read i k)) u (.normal v) t := by
  obtain ⟨B,r,f,x,u,_,eq,first,tail⟩ := past.start
  cases r <;> cases eq
  obtain ⟨C,r',g,y,w,_,same,second,last⟩ := tail.start
  cases r' <;> cases same
  cases last.stationary
  exact ⟨_,first,second⟩

theorem written {target sources i k v reply} {out : Objects.Completion Objects.Value}
    (ok : Handles ops port)
    (run : Execution port h (program target sources) ⟨out,t,xs ++ .write i k v reply :: ys⟩) :
    ∃ prior j d before mid live post residual k',
      xs = prior ++ [.own j k (.normal d),.read j k (.normal v)] ∧
      d.any Descriptor.enumerable = true ∧
      Prefix port h (program target sources) prior before residual ∧
      Runs machine (port (.own j k)) before (.normal d) mid ∧
      Runs machine (port (.read j k)) mid (.normal v) live ∧
      Runs machine (port (.write i k v)) live reply post ∧
      Prefix port h (program target sources) xs live (.step (.write i k v) k') ∧
      k' false = .typeError ∧ Continue port k' post reply out t ys := by
  obtain ⟨live,post,k',past,hit,left⟩ := write.mp ((locate ok).mp run)
  obtain ⟨stop,prior,j,d,rfl,visible⟩ := past.write
  obtain ⟨before,p,first,steps⟩ := past.bisect
  obtain ⟨mid,own,get⟩ := inputs steps
  exact ⟨prior,j,d,before,mid,live,post,p,k',rfl,visible,first,own,get,hit,past,stop,left⟩

end JsProof.JSCert.Registered.TransferVM
