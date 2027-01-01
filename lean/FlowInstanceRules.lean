import FlowInstanceMatch
import FlowProxyTarget
import FlowForwardContracts

/-!
Composition rules for the operator. The receiver, argument list and
post-getter heap are all part of the call obligation. Ordinary functions
and user-provided symbol methods go through the same contract boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Instance

variable {sys : Machine} {m : Module} {s t u w : World} {cs : Contracts}
  {i f : Nat} {x y : Val} {out : Reply} {e : Abrupt} {l r : Expr}

def verdict : Reply → Reply
  | .error err => .error err
  | .ok value => .ok (flag (truth value))

theorem custom (selected : Runs sys (Proxy.method m i hasInstanceKey) s (.ok (some f)) u) :
    Runs sys (check m i x) s out t ↔
      ∃ answer, Runs sys (.send (.invoke f (.object i) [x])) u answer t ∧ out = verdict answer := by
  rw [check,Proxy.after_ok selected]
  constructor
  · intro h
    obtain ⟨a,v,run,done⟩ := Runs.bind_iff.mp h
    cases a <;> cases done <;> exact ⟨_,run,rfl⟩
  · rintro ⟨answer,run,rfl⟩
    cases answer with
    | ok => exact run.thenDo .done
    | error => exact run.aborted

theorem missing (absent : Runs sys (Proxy.method m i hasInstanceKey) s (.ok none) u) :
    Runs sys (check m i x) s out t ↔
      Runs sys (if Proxy.enabled m u.heap i then ordinary m (.object i) x else Act.stop .typeError)
        u out t := by
  rw [check,Proxy.after_ok absent]
  exact Runs.read_iff

theorem method_error (bad : Runs sys (Proxy.method m i hasInstanceKey) s (.error e) t) :
    Runs sys (check m i x) s (.error e) t :=
  bad.aborted

theorem invalid_target (invalid : ∀ j, y ≠ .object j) :
    Runs sys (test x y) s (.error .typeError) s := by
  cases y with
  | object i => exact False.elim (invalid i rfl)
  | _ => exact .done

theorem guarded_iff :
    Runs (guarded m cs) (test x (.object i)) s out t ↔
      Runs (guarded m cs) (check m i x) s out t := by
  rw [test,Runs.send_iff]
  exact ⟨And.right,fun h => ⟨trivial,h⟩⟩

theorem builtin :
    Runs (guarded m cs) (.send (.invoke (Module.instanceMethod m) y [x])) s out t ↔
      ∃ u, Runs (guarded m cs) (ordinary m y x) ⟨s.heap,[[]],y⟩ out u ∧
        t = {s with heap := u.heap} := by
  exact Runs.native_iff (n := Module.methodTable.length + 4)
    (name := "[Symbol.hasInstance]") (op := .hasInstance) rfl

theorem bound_first {target : BoundFunction}
    (callable : Proxy.enabled m s.heap i = true) (slot : boundAt s.heap i = some target) :
    Runs sys (ordinary m (.object i) x) s out t ↔
      Runs sys (test x (.object target.target)) s out t := by
  rw [ordinary,Runs.read_iff]
  dsimp only
  rw [callable,slot]
  exact Iff.rfl

theorem expression (left : Runs sys (eval m l) s (.ok x) u)
    (right : Runs sys (eval m r) u (.ok y) w)
    (checked : Runs sys (test x y) w out t) :
    Runs sys (eval m (.instanceOf l r)) s out t := by
  rw [eval,force,evaluate]
  cases out with
  | ok => exact (left.thenDo (right.thenDo checked.rvalue)).thenDo .done
  | error =>
    unfold rvalue
    exact (left.thenDo (right.thenDo checked.aborted)).aborted

theorem left_error (bad : Runs sys (eval m l) s (.error e) t) :
    Runs sys (eval m (.instanceOf l r)) s (.error e) t := by
  rw [eval,force,evaluate]
  exact bad.aborted.aborted

theorem right_error (left : Runs sys (eval m l) s (.ok x) u)
    (bad : Runs sys (eval m r) u (.error e) t) :
    Runs sys (eval m (.instanceOf l r)) s (.error e) t := by
  rw [eval,force,evaluate]
  exact (left.thenDo bad.aborted).aborted

end JsProof.Flow.Instance
