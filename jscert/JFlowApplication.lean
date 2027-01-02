import JFlowRequire

/-!
Call composition for exit values, including argument failures and
exceptions. A call sees the world after evaluating all arguments. An
abrupt argument skips the rest of the argument list and the invocation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Application
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

variable {sys : Machine} {s t u w z : World} {m : Module} {cs : Contracts}
  {fn : Flow.Decl} {c : Flow.Contract} {i : Nat} {name : String} {r : Reply}
  {callee arg : Flow.Expr} {es : List Flow.Expr} {vs : List Val}
  {target : Operand} {err : Abrupt} {v : Val}

theorem stop {A B : Type} {p : Action A} {k : A → Action B}
    (failed : Runs sys p s (.error err) t) :
    Runs sys (Act.bind p k) s (.error err) t := by
  rw [Act.bind]
  exact failed.bind .done

theorem first_error (failed : Runs sys (eval m arg) s (.error err) t) :
    Runs sys (arguments m (arg :: es)) s (.error err) t := by
  rw [arguments]
  exact stop failed

theorem later_error (head : Runs sys (eval m arg) s (.ok v) u)
    (failed : Runs sys (arguments m es) u (.error err) t) :
    Runs sys (arguments m (arg :: es)) s (.error err) t := by
  rw [arguments]
  exact head.thenDo (stop failed)

theorem call (lookup : Runs sys (evaluate m callee) s (.ok target) u)
    (read : Runs sys (target.get m) u (.ok (.object i)) w)
    (args : Runs sys (arguments m es) w (.ok vs) z)
    (step : Runs sys (.send (.invoke i target.receiver vs)) z r t) :
    Runs sys (eval m (.call callee es)) s r t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  exact lookup.thenDo (read.thenDo (args.thenDo step))

theorem arguments_error (lookup : Runs sys (evaluate m callee) s (.ok target) u)
    (read : Runs sys (target.get m) u (.ok v) w)
    (failed : Runs sys (arguments m es) w (.error err) t) :
    Runs sys (eval m (.call callee es)) s (.error err) t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  exact lookup.thenDo (read.thenDo (stop failed))

theorem callee_error (failed : Runs sys (evaluate m callee) s (.error err) t) :
    Runs sys (eval m (.call callee es)) s (.error err) t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  exact stop failed

theorem getter_error (lookup : Runs sys (evaluate m callee) s (.ok target) u)
    (failed : Runs sys (target.get m) u (.error err) t) :
    Runs sys (eval m (.call callee es)) s (.error err) t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  exact lookup.thenDo (stop failed)

theorem named (read : Module.lookup m s name = some (.object i))
    (args : Runs sys (arguments m es) s (.ok vs) u)
    (invoke : Runs sys (.send (.invoke i .undef vs)) u r t) :
    Runs sys (eval m (.call (.ident name) es)) s r t :=
  call (target := .ref (.localVar name)) (u := s) .done (Runs.localValue read) args invoke

theorem named_error (read : Module.lookup m s name = some v)
    (args : Runs sys (arguments m es) s (.error err) t) :
    Runs sys (eval m (.call (.ident name) es)) s (.error err) t :=
  arguments_error (target := .ref (.localVar name)) (u := s) .done (Runs.localValue read) args

theorem contract (satisfies : Satisfies m cs fn c)
    (lookup : Runs (guarded m cs) (evaluate m callee) s (.ok target) u)
    (read : Runs (guarded m cs) (target.get m) u (.ok (.object i)) w)
    (args : Runs (guarded m cs) (arguments m es) w (.ok vs) z)
    (found : Module.functionAt m i = some fn) (listed : contractAt cs i = some c)
    (pre : c.pre z.heap target.receiver vs) :
    wp (guarded m cs) (eval m (.call callee es)) (c.ensures z target.receiver vs) s := by
  obtain ⟨out,last,ran,post⟩ := satisfies.invoke (s := z) found listed pre
  exact ⟨out,last,call lookup read args ran,post⟩

theorem invoke (found : Module.functionAt m i = some fn)
    (ok : permit m cs (.invoke i v vs) s)
    (inside : Runs (guarded m cs) (body m fn.body) (Certificate.entry fn s.heap v vs) r t) :
    Runs (guarded m cs) (.send (.invoke i v vs)) s r {s with heap := t.heap} := by
  apply Runs.send_iff.mpr
  refine ⟨ok,?_⟩
  change Runs _ (expand m (.invoke i v vs)) _ _ _
  rw [expand,found]
  exact .read (.write (inside.bind (.read (.write .done))))

theorem returned {answer : Integers.Answer}
    (got : Runs sys (eval m arg) s (Exponent.result answer) t) :
    Runs sys (body m [.ret arg]) s (Exponent.result answer) t := by
  cases answer with
  | ok x => exact Runs.returned got
  | error err =>
    apply Runs.returnedError _ got
    cases err with
    | typeError => exact .inl rfl
    | rangeError => exact .inr (.inl rfl)
    | referenceError => exact .inr (.inr (.inl rfl))
    | thrown v => exact .inr (.inr (.inr ⟨v,rfl⟩))


theorem next_iff {A B : Type} {p : Action A} {k : A → Action B} {out : Exit B} {x : A}
    (first : Runs sys p s (.ok x) u) :
    Runs sys (Act.bind p k) s out t ↔ Runs sys (k x) u out t := by
  constructor
  · intro ran
    obtain ⟨_,_,one,two⟩ := Runs.bind_iff.mp ran
    obtain ⟨rfl,rfl⟩ := first.deterministic one
    exact two
  · exact first.thenDo

theorem prefix_run {A B : Type} {p : Action A} {k : A → Action B} {out : Exit B}
    (ran : Runs sys (Act.bind p k) s out t) :
    ∃ a u, Runs sys p s a u := by
  obtain ⟨a,u,first,_⟩ := Runs.bind_iff.mp ran
  exact ⟨a,u,first⟩

theorem returned_prefix (ran : Runs sys (body m [.ret arg]) s r t) :
    ∃ a u, Runs sys (eval m arg) s a u := by
  obtain ⟨_,_,stmts,_⟩ := Runs.bind_iff.mp ran
  rw [execList] at stmts
  obtain ⟨_,_,stmt⟩ := prefix_run stmts
  rw [exec] at stmt
  exact prefix_run stmt

theorem invoked_prefix (found : Module.functionAt m i = some fn)
    (ran : Runs (guarded m cs) (.send (.invoke i v vs)) s r t) :
    ∃ out last, Runs (guarded m cs) (body m fn.body)
      (Certificate.entry fn s.heap v vs) out last := by
  have proof : wp (guarded m cs) (expand m (.invoke i v vs)) (fun _ _ => True) s :=
    ⟨_,_,(Runs.send_iff.mp ran).2,trivial⟩
  rw [expand,found] at proof
  obtain ⟨o,u,inside,_⟩ := wp.enter.mp proof
  exact ⟨o,u,inside⟩

theorem named_prefix (read : Module.lookup m s name = some (.object i))
    (ran : Runs sys (eval m (.call (.ident name) es)) s r t) :
    Runs sys (Act.bind (arguments m es) (fun vs => .send (.invoke i .undef vs))) s r t := by
  have lookup : Runs sys (evaluate m (.ident name)) s (.ok (.ref (.localVar name))) s := .done
  have get : Runs sys (Operand.get m (.ref (.localVar name))) s (.ok (.object i)) s :=
    Runs.localValue read
  rw [eval,evaluate,Runs.force_bind_iff,next_iff lookup,callTarget,next_iff get] at ran
  exact ran

theorem invoke_iff (lookup : Runs sys (evaluate m callee) s (.ok target) u)
    (read : Runs sys (target.get m) u (.ok (.object i)) w)
    (args : Runs sys (arguments m es) w (.ok vs) z) :
    Runs sys (eval m (.call callee es)) s r t ↔
      sys.permit (.invoke i target.receiver vs) z ∧
      Runs sys (sys.expand (.invoke i target.receiver vs)) z r t := by
  rw [eval,evaluate,Runs.force_bind_iff,next_iff lookup,callTarget,next_iff read,next_iff args]
  exact Runs.send_iff

theorem requires (lookup : Runs (guarded m cs) (evaluate m callee) s (.ok target) u)
    (read : Runs (guarded m cs) (target.get m) u (.ok (.object i)) w)
    (args : Runs (guarded m cs) (arguments m es) w (.ok vs) z)
    (found : Module.functionAt m i = some fn) (listed : contractAt cs i = some c)
    (named : c.name = fn.name) :
    Runs (guarded m cs) (eval m (.call callee es)) s r t ↔
      c.pre z.heap target.receiver vs ∧
      Runs (guarded m cs) (functionBody m fn target.receiver vs) z r t := by
  rw [invoke_iff lookup read args]
  change permit m cs (.invoke i target.receiver vs) z ∧ Runs (guarded m cs) (expand m (.invoke i target.receiver vs)) z r t ↔ _
  rw [permit_iff found listed named,expand,found]

end JsProof.JSCert.FlowBridge.Application
