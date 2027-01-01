import FlowCallable
import FlowForwardExact

/-!
A method call first obtains its target, then evaluates its arguments.
Check the contract at the request that actually enters the target,
after the last successful argument read. A throwing read has no such
request. The same rule applies when an intrinsic was borrowed earlier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
namespace Forward
variable {m : Module} {cs : Contracts} {s t : World} {sys : Machine}
  {id : Nat} {arg : Val} {q : Input} {out : Reply}

theorem dispatch_iff (on : enabled m s.heap id = true) :
    Runs sys (run (active m) arg q (.object id)) s out t ↔
    (∃ err, Runs sys (collect (active m) q) s (.error err) t ∧ out = .error err) ∨
      ∃ xs u, Runs sys (collect (active m) q) s (.ok xs) u ∧
        Runs sys (.send (.invoke id arg xs)) u out t := by
  rw [run,Runs.read_iff]
  change Runs _ (if enabled m s.heap id then _ else _) _ _ _ ↔ _
  rw [ite_eq_left on,Callback.Algorithm.bind,Runs.bind_iff]
  constructor
  · rintro ⟨tag,u,head,tail⟩
    cases tag with
    | ok xs => exact .inr ⟨xs,u,head,tail⟩
    | error e =>
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp tail
      exact .inl ⟨e,head,rfl⟩
  · rintro (⟨e,failed,rfl⟩ | ⟨xs,u,got,call⟩)
    · exact ⟨_,_,failed,.done⟩
    · exact ⟨_,_,got,call⟩

theorem rejected (off : enabled m s.heap id = false) :
    Runs sys (run (active m) arg q (.object id)) s (.error .typeError) s := by
  rw [run,Runs.read_iff]
  change Runs _ (if enabled m s.heap id then _ else _) _ _ _
  rw [off]
  exact .done

theorem no_target {e : Abrupt} (on : enabled m s.heap id = true)
    (failed : Runs sys (collect (active m) q) s (.error e) t) :
    Runs sys (run (active m) arg q (.object id)) s (.error e) t ∧
      ∀ xs u, ¬ Runs sys (collect (active m) q) s (.ok xs) u := by
  refine ⟨(dispatch_iff on).mpr (.inl ⟨_,failed,rfl⟩),?_⟩
  intro xs u got
  cases (failed.deterministic got).1

theorem target_iff {xs : List Val} {u : World} (on : enabled m s.heap id = true)
    (got : Runs sys (collect (active m) q) s (.ok xs) u) :
    Runs sys (run (active m) arg q (.object id)) s out t ↔
      Runs sys (.send (.invoke id arg xs)) u out t := by
  rw [dispatch_iff on]
  constructor
  · rintro (⟨e,bad,_⟩ | ⟨ys,w,seen,ran⟩)
    · cases (bad.deterministic got).1
    · obtain ⟨same,rfl⟩ := seen.deterministic got
      cases same
      exact ran
  · exact fun ran => .inr ⟨_,_,got,ran⟩

theorem required {fn : Decl} {c : Contract} {xs : List Val} {u : World}
    (found : Module.functionAt m id = some fn) (listed : contractAt cs id = some c)
    (named : c.name = fn.name)
    (got : Runs (guarded m cs) (collect (active m) q) s (.ok xs) u)
    (ran : Runs (guarded m cs) (run (active m) arg q (.object id)) s out t) :
    c.pre u.heap arg xs := by
  have on : enabled m s.heap id = true := by
    apply Module.static_callable
    rw [Module.callableAt,found]
    rfl
  have called := (target_iff on got).mp ran
  exact (permit_iff found listed named).mp (Runs.send_iff.mp called).1

def callId (m : Module) := Module.builtin m Module.methodTable.length
def applyId (m : Module) := Module.builtin m (Module.methodTable.length + 1)

theorem static_read {fn : Callable} (hit : Module.callableAt m id = some fn)
    (s : World) (sys : Machine) :
    Runs sys (Act.readAt m id (key "call")) s (.ok (.object (callId m))) s ∧
    Runs sys (Act.readAt m id (key "apply")) s (.ok (.object (applyId m))) s := by
  constructor <;> rw [Act.readAt,Runs.read_iff,Proxy.readBarrier,Module.callableIn,hit] <;>
    exact .done

theorem inherited {fn : Callable} (regular : Proxy.exotic s.heap id = false) (root : Act.compact s.heap id = true)
    (hit : Module.callableIn m s.heap id = some fn)
    (a : (s.heap.node id).bind (·.own (key "call")) = none)
    (b : (s.heap.node id).bind (·.own (key "apply")) = none) (sys : Machine) :
    Runs sys (Act.readAt m id (key "call")) s (.ok (.object (callId m))) s ∧
    Runs sys (Act.readAt m id (key "apply")) s (.ok (.object (applyId m))) s := by
  have x : Act.hiddenFunctionKey s.heap id (key "call") = true := by
    rw [Act.hiddenFunctionKey.eq_def,a]; rfl
  have y : Act.hiddenFunctionKey s.heap id (key "apply") = true := by
    rw [Act.hiddenFunctionKey.eq_def,b]; rfl
  constructor
  · rw [Act.readAt,Runs.read_iff,Proxy.simple_read (Act.compact_path regular root _),hit,x]
    dsimp only
    cases (Module.callableAt m id).isNone && fn.functionName.isSome <;>
      first | exact .done | rw [Act.readExtra,Act.extraProperty,root]; exact .done
  · rw [Act.readAt,Runs.read_iff,Proxy.simple_read (Act.compact_path regular root _),hit,y]
    dsimp only
    cases (Module.callableAt m id).isNone && fn.functionName.isSome <;>
      first | exact .done | rw [Act.readExtra,Act.extraProperty,root]; exact .done

end Forward
end JsProof.Flow
