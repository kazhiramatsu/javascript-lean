import FlowProgress

/-!
Composition rules for symbolic executions. Each step has an explicit
incoming and outgoing world. Callees can be discharged with their own
contracts, independently of the continuation at the call site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

variable {A B : Type} {sys : Machine} {s t u : World} {m : Module}
  {p : Action A} {a : A} {r : Exit B} {k : A → Action B}

theorem Runs.thenDo (first : Runs sys p s (.ok a) u)
    (second : Runs sys (k a) u r t) : Runs sys (Act.bind p k) s r t := by
  unfold Act.bind
  exact first.bind second

theorem Runs.lift {why : String} {value : Option (Exit A)} {v : Exit A}
    (h : value = some v) : Runs sys (Act.lift why value) s v s := by
  cases h
  exact .done

theorem Runs.rvalue {x : Val} {exp : Action Val} (h : Runs sys exp s (.ok x) t) :
    Runs sys (rvalue exp) s (.ok (.value x)) t := by
  unfold JsProof.Flow.rvalue
  exact h.thenDo .done

theorem Runs.value {x : Val} {expr : Expr}
    (h : Runs sys (evaluate m expr) s (.ok (.value x)) t) :
    Runs sys (eval m expr) s (.ok x) t := by
  unfold eval force
  exact h.thenDo .done

theorem Runs.localValue {x : Val} {name : String}
    (h : Module.lookup m s name = some x) :
    Runs sys (eval m (.ident name)) s (.ok x) s := by
  change Runs sys (Act.localValue m name) s _ _
  apply Runs.read
  rw [Module.lookup_iff.mp h]
  exact .done

theorem Runs.binary {op : Binary} {e f : Expr} {x y z : Val}
    (left : Runs sys (eval m e) s (.ok x) u)
    (strict : shortCircuit op x = none)
    (right : Runs sys (eval m f) u (.ok y) t)
    (result : primitiveBinary op x y = some (.ok z)) :
    Runs sys (eval m (.binary op e f)) s (.ok z) t := by
  apply Runs.value
  rw [evaluate]
  apply left.thenDo
  apply Runs.rvalue
  rw [combine,strict]
  apply right.thenDo
  rw [SourceConversion.binaryOp,result]
  exact .done

theorem Runs.returned {e : Expr} {v : Val} {rest : List Stmt}
    (value : Runs sys (eval m e) s (.ok v) t) :
    Runs sys (Act.finishCall (execList m (.ret e :: rest))) s (.ok v) t := by
  have stmt : Runs sys (exec m (.ret e)) s (.error (.ret v)) t := by
    rw [exec]
    exact value.thenDo .done
  have stmts : Runs sys (execList m (.ret e :: rest)) s (.error (.ret v)) t := by
    rw [execList,Act.bind]
    exact stmt.bind .done
  unfold Act.finishCall
  exact stmts.bind .done

theorem wp.next {q : Request} {f : Reply → Plan World Request Reply A}
    {goal : Post World A} {post : Post World Reply}
    (sent : wp sys (.send q) post s)
    (after : ∀ x u, post x u → wp sys (f x) goal u) :
    wp sys (.request q f) goal s := by
  obtain ⟨ok,run⟩ := wp.send_iff.mp sent
  exact wp.request.mpr ⟨ok,run.consequence after⟩

theorem wp.statement {stmt : Stmt} {rest : List Stmt} {goal : Post World Reply}
    (step : Runs sys (exec m stmt) s (.ok ()) t)
    (tail : wp sys (Act.finishCall (execList m rest)) goal t) :
    wp sys (Act.finishCall (execList m (stmt :: rest))) goal s := by
  rw [execList,Act.finishCall,wp.bind_iff,wp.thenDo]
  refine ⟨_,_,step,?_⟩
  exact wp.bind_iff.mp tail

theorem Runs.branch {e : Expr} {v : Val} {yes no : Stmt} {out : Exit Unit}
    (cond : Runs sys (eval m e) s (.ok v) u)
    (body : Runs sys (if truth v then exec m yes else exec m no) u out t) :
    Runs sys (exec m (.branch e yes no)) s out t := by
  rw [exec]
  exact cond.thenDo body

end JsProof.Flow
