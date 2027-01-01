import FlowLoops

/-!
Small compositional rules for stateful statements. They leave lookup,
RHS evaluation and the actual update as separate proof obligations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
variable {m : Module} {sys : Machine} {s t u : World} {a : Stmt} {ss : List Stmt}
  {name : String} {out : Exit Unit} {e : Expr} {v : Val} {frames : List Frame}

theorem Runs.assignLocal (rhs : Runs sys (eval m e) s (.ok v) t)
    (write : Env.assignment t name v = some (.ok (frames,none))) :
    Runs sys (eval m (.assign (.ident name) e)) s (.ok v) {t with frames := frames} := by
  apply Runs.value
  rw [evaluate,evaluate]
  change Runs sys (JsProof.Flow.rvalue (Act.bind (eval m e) (Act.assignLocal name))) _ _ _
  apply Runs.rvalue
  apply rhs.thenDo
  unfold Act.assignLocal
  apply Runs.read
  rw [write]
  exact .write .done

theorem Runs.sequence (first : Runs sys (exec m a) s (.ok ()) u)
    (tail : Runs sys (execList m ss) u out t) :
    Runs sys (execList m (a :: ss)) s out t := by
  rw [execList]
  exact first.thenDo tail

theorem Runs.abrupt {err : Abrupt}
    (first : Runs sys (exec m a) s (.error err) t) :
    Runs sys (execList m (a :: ss)) s (.error err) t := by
  rw [execList,Act.bind]
  exact first.bind .done

theorem Runs.earlyReturn (first : Runs sys (exec m a) s (.error (.ret v)) t) :
    Runs sys (Act.finishCall (execList m (a :: ss))) s (.ok v) t := by
  unfold Act.finishCall
  exact (first.abrupt (ss := ss)).bind .done

theorem Runs.block {localFrame : Frame}
    (body : Runs sys (execList m ss) {s with frames := [] :: s.frames}
      out {t with frames := localFrame :: t.frames}) :
    Runs sys (exec m (.block ss)) s out t := by
  rw [exec,Act.scope]
  apply Runs.read
  apply Runs.write
  exact body.bind (.read (.write .done))

theorem Runs.returnedError {err : Abrupt}
    (exception : err = .typeError ∨ err = .rangeError ∨ err = .referenceError ∨ ∃ x, err = .throwValue x)
    (value : Runs sys (eval m e) s (.error err) t) :
    Runs sys (Act.finishCall (execList m (.ret e :: ss))) s (.error err) t := by
  have stmt : Runs sys (exec m (.ret e)) s (.error err) t := by
    rw [exec,Act.bind]
    exact value.bind .done
  have body := stmt.abrupt (ss := ss)
  unfold Act.finishCall
  rcases exception with rfl | rfl | rfl | ⟨x,rfl⟩ <;> exact body.bind .done

theorem Runs.return_throw (err : Runs sys (eval m e) s (.error (.throwValue v)) t) :
    Runs sys (Act.finishCall (execList m (.ret e :: ss))) s (.error (.throwValue v)) t := by
  have stmt : Runs sys (exec m (.ret e)) s (.error (.throwValue v)) t := by
    rw [exec,Act.bind]
    exact err.bind .done
  have cmds : Runs sys (execList m (.ret e :: ss)) s (.error (.throwValue v)) t := by
    rw [execList,Act.bind]
    exact stmt.bind .done
  unfold Act.finishCall
  exact cmds.bind .done

theorem Runs.raise (value : Runs sys (eval m e) s (.ok v) t) :
    Runs sys (exec m (.raise e)) s (.error (.throwValue v)) t := by
  rw [exec]
  exact value.thenDo .done

theorem Runs.iterate {test body} {x : Val}
    (loop : Runs sys (.send (.iterate test body none)) s (.ok x) t) :
    Runs sys (exec m (.loop test body)) s (.ok ()) t := by
  rw [exec,Act.discard]
  exact loop.thenDo .done

end JsProof.Flow
