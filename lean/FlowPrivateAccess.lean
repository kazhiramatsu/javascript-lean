import FlowPrivateRules
import FlowConstructionTarget
import FlowPrefix

/-!
A private reference postpones the brand check until GetValue or PutValue.
This section records the precise sequencing on failures, including writes
to an object which gains a brand while evaluating the right operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Brand
open Objects (Object)
open Construction (slot slot_params share_slot)

def named (fs : List Frame) (name : String) (id : Nat) : Prop :=
  slot ("#" ++ name) fs = some (.object id)

variable {sys : Machine} {m : Module} {s t u z w : World} {o : Object}
  {i id f : Nat} {base x v : Val} {name : String} {e rhs : Expr}
  {out : Reply} {err : Abrupt} {op : Binary} {xs : List Expr} {args : List Val}

theorem named_iff {fs : List Frame} :
    named fs name id ↔
      ∃ x, Env.find ("#" ++ name) fs = some ⟨x,.direct (.object id),false⟩ := by
  unfold named slot
  constructor
  · intro ok
    cases found : Env.find ("#" ++ name) fs with
    | none => rw [found] at ok; cases ok
    | some c =>
      obtain ⟨x,p,b⟩ := c
      rw [found] at ok
      cases p <;> cases b <;> cases ok
      exact ⟨x,rfl⟩
  · rintro ⟨_,eq⟩
    rw [eq]
    rfl

theorem captured {ps : List String} (clean : "#" ++ name ∉ ps)
    (bound : named s.frames name id) (body display args h recv) :
    let fn := Closure.save s ps body display
    named (fn.start args h recv).frames name id :=
  (slot_params clean args _).trans ((share_slot _ _).trans bound)

theorem resolved (bound : named s.frames name id) : Runs sys (owner name) s (.ok id) s := by
  obtain ⟨_,eq⟩ := named_iff.mp bound
  rw [owner,Runs.read_iff,eq]
  exact .done

theorem reference (first : Runs sys (eval m e) s (.ok base) u)
    (bound : named u.frames name id) :
    Runs sys (evaluate m (.privateGet e name)) s (.ok (.ref (.hidden base id name))) u := by
  rw [evaluate]
  exact first.thenDo ((resolved bound).thenDo .done)

theorem get (first : Runs sys (eval m e) s (.ok base) u)
    (bound : named u.frames name id) (access : Runs sys (read base id name) u out t) :
    Runs sys (eval m (.privateGet e name)) s out t :=
  (reference first bound).thenDo (k := Operand.get m) access

theorem presence (first : Runs sys (eval m e) s (.ok (.object i)) u)
    (bound : named u.frames name id) (live : u.heap.node i = some o) :
    Runs sys (eval m (.privateIn name e)) s (.ok (flag (find u.heap ⟨i,id,name⟩).isSome)) u := by
  apply Runs.value
  rw [evaluate]
  apply first.thenDo
  apply (resolved bound).thenDo
  apply Runs.rvalue
  rw [has,inspect_iff (a := ⟨i,id,name⟩) live]
  exact .done

theorem assignment_iff (first : Runs sys (eval m e) s (.ok base) u)
    (bound : named u.frames name id) (right : Runs sys (eval m rhs) u (.ok v) w) :
    Runs sys (eval m (.assign (.privateGet e name) rhs)) s out t ↔
      Runs sys (write base id name v) w out t := by
  rw [eval,evaluate,Runs.force_bind_iff,Runs.after_value (reference first bound),assignment]
  exact Runs.after_value (k := Act.write m (.hidden base id name)) right

theorem rhs_error (first : Runs sys (eval m e) s (.ok base) u)
    (bound : named u.frames name id) (bad : Runs sys (eval m rhs) u (.error err) t) :
    Runs sys (eval m (.assign (.privateGet e name) rhs)) s (.error err) t := by
  refine Runs.evalOperand (k := fun r => assignment m r (eval m rhs))
    (by (conv => lhs; rw [evaluate]); rfl) (reference first bound) ?_
  exact bad.aborted

theorem compound_error (first : Runs sys (eval m e) s (.ok base) u)
    (bound : named u.frames name id) (bad : Runs sys (read base id name) u (.error err) t)
    (op : Binary) (rhs : Expr) :
    Runs sys (eval m (.modify op (.privateGet e name) rhs)) s (.error err) t := by
  refine Runs.evalOperand (k := fun r => compound m r op (eval m rhs))
    (by (conv => lhs; rw [evaluate]); rfl) (reference first bound) ?_
  exact bad.aborted

theorem invoke (first : Runs sys (eval m e) s (.ok base) u)
    (bound : named u.frames name id) (access : Runs sys (read base id name) u (.ok v) w)
    (evaluated : Runs sys (arguments m xs) w (.ok args) z)
    (run : Runs sys (Act.invoke v base args) z out t) :
    Runs sys (eval m (.call (.privateGet e name) xs)) s out t := by
  refine Runs.evalOperand (k := fun target => callTarget m target (arguments m xs))
    (by conv => lhs; rw [evaluate]) (reference first bound) ?_
  unfold callTarget
  apply access.thenDo
  exact evaluated.thenDo run

end JsProof.Flow.Brand
