import JSourceMutableSequence

/-! Flow runs on an arbitrary caller heap with one writable parameter frame. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

variable {m : Flow.Module} {v : Flow.Val} {s : Flow.World} {jump b : Bool}

def Param.state (s : Flow.World) (v : Flow.Val) : Flow.World :=
  {s with frames := [Env.params ["x"] [v]]}

def Param.assign (b : Bool) : Flow.Expr :=
  .assign (.ident "x") (.lit (Flow.flag b))

def Param.flow : Param.Command → Flow.Stmt
  | .write bit => .expr (Param.assign bit)
  | .reset jump => .forLoop (.ident "x") (Param.assign false) (ParsedFor.body jump)

def Param.request (jump bit : Bool) : Request :=
  .iterate (.ident "x") (ParsedFor.body jump) (some (Param.assign bit))

theorem Param.put (m : Flow.Module) (s : Flow.World) (v : Flow.Val) (b : Bool) :
    Flow.Runs (system m) (eval m (Param.assign b)) (Param.state s v)
      (.ok (Flow.flag b)) (Param.state s (Flow.flag b)) :=
  .read (.write .done)

theorem Param.test (m : Flow.Module) (cs : Contracts) (s : Flow.World) (v : Flow.Val) (jump b : Bool) :
    let body := fun (yes : Bool) =>
      if !yes then Act.pure .undef
      else (exec m (ParsedFor.body jump)).bind fun
        | .ok _ | .error .nextLoop =>
          loopTail m (.ident "x") (ParsedFor.body jump) (some (Param.assign b))
        | .error .breakLoop => Act.pure .undef
        | .error e => Act.stop e
    ∀ reply last,
    Flow.Runs (guarded m cs) (expand m (Param.request jump b)) (Param.state s v) reply last ↔
      Flow.Runs (guarded m cs) (body (Flow.truth v)) (Param.state s v) reply last := by
  intro body reply last
  exact Flow.Runs.read_iff

theorem Param.off (m : Flow.Module) (cs : Contracts) (s : Flow.World) (off : Flow.truth v = false) (jump b : Bool) :
    Flow.Runs (guarded m cs) (expand m (Param.request jump b)) (Param.state s v)
      (.ok .undef) (Param.state s v) := by
  apply (Param.test m cs s v jump b _ _).mpr
  rw [off]
  exact .done

theorem Param.one (m : Flow.Module) (cs : Contracts) (s : Flow.World) (on : Flow.truth v = true) (jump : Bool) :
    Flow.Runs (guarded m cs) (expand m (Param.request jump false)) (Param.state s v)
      (.ok .undef) (Param.state s (Flow.flag false)) := by
  apply (Param.test m cs s v jump false _ _).mpr
  rw [on]
  have tail := Param.off (v:=Flow.flag false) m cs s rfl jump false
  cases jump <;> exact .read (.write (.read (.write (.read (.write (.request trivial tail .done))))))

theorem Param.exec_one (m : Flow.Module) (cs : Contracts) (s : Flow.World) (v : Flow.Val) (cmd : Param.Command) :
    Flow.Runs (guarded m cs) (exec m (Param.flow cmd)) (Param.state s v)
      (.ok ()) (Param.state s (Param.value cmd v)) := by
  cases cmd with
  | write bit => exact .read (.write .done)
  | reset jump =>
    change Flow.Runs _ _ _ _ (Param.state s (Param.after v))
    unfold Param.after
    cases bit : Flow.truth v with
    | false => exact .request trivial (Param.off m cs s bit jump false) .done
    | true => exact .request trivial (Param.one m cs s bit jump) .done

def Param.instructions (cmds : List Param.Command) : List Flow.Stmt :=
  cmds.map Param.flow ++ [.ret (.ident "x")]

theorem Param.exec_guarded (m : Flow.Module) (cs : Contracts) (s : Flow.World) (v : Flow.Val)
    (cmds : List Param.Command) :
    Flow.Runs (guarded m cs) (execList m (Param.instructions cmds)) (Param.state s v)
      (.error (.ret (Param.compute cmds v))) (Param.state s (Param.compute cmds v)) := by
  induction cmds generalizing v with
  | nil => exact .read .done
  | cons cmd cmds ih =>
    change Flow.Runs _ (execList m (Param.flow cmd :: Param.instructions cmds)) _ _ _
    rw [execList,Act.bind]
    exact Flow.Runs.bind_iff.mpr ⟨_,_,Param.exec_one m cs s v cmd,ih (Param.value cmd v)⟩

theorem Param.exec_all (m : Flow.Module) (s : Flow.World) (v : Flow.Val)
    (cmds : List Param.Command) :
    Flow.Runs (system m) (execList m (Param.instructions cmds)) (Param.state s v)
      (.error (.ret (Param.compute cmds v))) (Param.state s (Param.compute cmds v)) := by
  exact (Param.exec_guarded m [] s v cmds).erase

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.put
#print axioms JsProof.JSCert.Source.Param.test
#print axioms JsProof.JSCert.Source.Param.off
#print axioms JsProof.JSCert.Source.Param.one
#print axioms JsProof.JSCert.Source.Param.exec_one
#print axioms JsProof.JSCert.Source.Param.exec_guarded
#print axioms JsProof.JSCert.Source.Param.exec_all
