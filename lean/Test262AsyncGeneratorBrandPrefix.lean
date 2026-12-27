import Test262AsyncGeneratorBrandLaunch
import Test262AsyncGeneratorBrandEngine

/-!
The first wave has a fixed order even though the acceptance condition tests only coverage. Every method result is already rejected before the first reaction runs. Each is still present when all jobs have drained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
open AsyncEdge (issue)
variable {p : Program} {s t : World} {js : List Job}

theorem queued (cs : List Call) (ops : Ops) {i : Nat} {a b : Tasks}
    (fresh : a.fresh = request i) (run : issue a (rejectAll i cs ++ ops) = some b) :
    ∃ more, b.queue = a.queue ++ tests i cs ++ more := by
  induction cs generalizing a i with
  | nil =>
    obtain ⟨more,order,_⟩ := AsyncEdge.issued run
    exact ⟨more,by rw [tests,List.append_nil,order]⟩
  | cons c cs ih =>
    rw [rejectAll,List.append_assoc,launch_step a i c.expected _ fresh] at run
    obtain ⟨more,order⟩ := ih (next_free c.expected fresh) run
    refine ⟨more,?_⟩
    rw [order,(first_later a i c.expected fresh).2.2,List.append_assoc _ [_],tests]
    rfl

theorem ready (before : List Call) (c : Call) (after : List Call) (ops : Ops)
    {i : Nat} {a b : Tasks} (fresh : a.fresh = request i)
    (run : issue a (rejectAll i (before ++ c :: after) ++ ops) = some b) :
    request (i+before.length) < b.fresh ∧
    b.lookup (request (i+before.length)) = some (.settled (fault (i+before.length))) := by
  induction before generalizing i a with
  | nil =>
    rw [List.nil_append,rejectAll,List.append_assoc,launch_step a i c.expected _ fresh] at run
    obtain ⟨_,_,change⟩ := AsyncEdge.issued run
    obtain ⟨valid,known,_⟩ := first_later a i c.expected fresh
    exact ⟨Nat.lt_of_lt_of_le valid change.fresh,change.retain valid known⟩
  | cons x xs ih =>
    rw [List.cons_append,rejectAll,List.append_assoc,launch_step a i x.expected _ fresh] at run
    have tail := ih (next_free x.expected fresh) run
    rw [Nat.succ_add] at tail
    exact tail

theorem launched (run : p.driver.launch = some s) :
    issue {} (rejectAll 0 p.calls ++ p.attach) = some s.tasks := by
  change (issue {} p.commands >>= fun w => some (AsyncEdge.World.mk p.initial w)) = some s at run
  obtain ⟨_,done,ok⟩ := AsyncEdge.bind_some run
  cases ok
  exact done

theorem starts (run : p.driver.launch = some s) :
    ∃ more, s.tasks.queue = tests 0 p.calls ++ more := by
  obtain ⟨more,head⟩ := queued p.calls p.attach (i := 0) rfl (launched run)
  exact ⟨more,head⟩

theorem first_wave (ok : AsyncEdge.Execution p.driver s js t) :
    ∃ rest, js = tests 0 p.calls ++ rest := by
  obtain ⟨more,head⟩ := starts ok.start
  obtain ⟨tail,order,_⟩ := ok.queue
  exact ⟨more ++ tail,by rw [order,head,List.append_assoc]⟩

theorem initial_rejections (run : p.driver.launch = some s)
    {before after : List Call} {c : Call} (eq : p.calls = before ++ c :: after) :
    request before.length < s.tasks.fresh ∧
    s.tasks.lookup (request before.length) = some (.settled (fault before.length)) := by
  have ops := launched run
  rw [eq] at ops
  have h := ready before c after p.attach (i := 0) rfl ops
  rw [Nat.zero_add] at h
  exact h

end JsProof.Test262.AsyncGeneratorBrand
