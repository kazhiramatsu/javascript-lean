import FlowConditionFile

/-!
Rules for composing exact budgets in recursive source programs. The
value of an argument and the world after computing it are independent
of its cost. Calls, operands and continuations may all have effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Conditions.Depth

variable {A B : Type} {sys : Machine} {s t u : World} {m : Module}
  {p : Action A} {a : A} {r : Exit B} {k : A → Action B} {i j d : Nat}

theorem thenDo (first : Depth sys p s (.ok a) u i) (next : Depth sys (k a) u r t j) :
    Depth sys (Act.bind p k) s r t (max i j) := by
  unfold Act.bind
  exact first.bind next

theorem wrap {x : Val} {exp : Action Val} (cost : Depth sys exp s (.ok x) t d) :
    Depth sys (rvalue exp) s (.ok (.value x)) t d := by
  unfold rvalue
  rw [← Nat.max_eq_left (Nat.zero_le d)]
  exact cost.thenDo done

theorem value {x : Val} {expr : Expr}
    (cost : Depth sys (evaluate m expr) s (.ok (.value x)) t d) :
    Depth sys (eval m expr) s (.ok x) t d := by
  unfold eval force
  rw [← Nat.max_eq_left (Nat.zero_le d)]
  exact cost.thenDo done

theorem binary {op : Binary} {e f : Expr} {x y z : Val}
    (left : Depth sys (eval m e) s (.ok x) u i)
    (strict : shortCircuit op x = none)
    (right : Depth sys (eval m f) u (.ok y) t j)
    (result : primitiveBinary op x y = some (.ok z)) :
    Depth sys (eval m (.binary op e f)) s (.ok z) t (max i j) := by
  apply value
  rw [evaluate]
  apply left.thenDo
  apply wrap
  rw [combine,strict,← Nat.max_eq_left (Nat.zero_le j)]
  apply right.thenDo
  rw [SourceConversion.binaryOp,result]
  exact done

theorem namedCall {name : String} {es : List Expr} {vs : List Val} {v : Val} {id : Nat}
    (lookup : Module.lookup m s name = some (.object id))
    (args : Depth sys (arguments m es) s (.ok vs) u i)
    (call : Depth sys (.send (.invoke id .undef vs)) u (.ok v) t j) :
    Depth sys (eval m (.call (.ident name) es)) s (.ok v) t (max i j) := by
  apply value
  rw [evaluate]
  change Depth sys (rvalue (callTarget m (.ref (.localVar name)) (arguments m es))) s _ _ _
  apply wrap
  have get : Depth sys (Act.localValue m name) s (.ok (.object id)) s 0 := by
    apply read
    rw [Module.lookup_iff.mp lookup]
    exact done
  rw [callTarget,← Nat.max_eq_right (Nat.zero_le (max i j))]
  exact get.thenDo (args.thenDo call)

theorem returned {e : Expr} {v : Val} {rest : List Stmt}
    (cost : Depth sys (eval m e) s (.ok v) t d) :
    Depth sys (Act.finishCall (execList m (.ret e :: rest))) s (.ok v) t d := by
  have stmt : Depth sys (exec m (.ret e)) s (.error (.ret v)) t d := by
    rw [exec,← Nat.max_eq_left (Nat.zero_le d)]
    exact cost.thenDo done
  have stmts : Depth sys (execList m (.ret e :: rest)) s (.error (.ret v)) t d := by
    rw [execList,Act.bind,← Nat.max_eq_left (Nat.zero_le d)]
    exact stmt.bind done
  rw [Act.finishCall,← Nat.max_eq_left (Nat.zero_le d)]
  exact stmts.bind done

theorem statement {stmt : Stmt} {rest : List Stmt} {out : Reply}
    (step : Depth sys (exec m stmt) s (.ok ()) u i)
    (tail : Depth sys (Act.finishCall (execList m rest)) u out t j) :
    Depth sys (Act.finishCall (execList m (stmt :: rest))) s out t (max i j) := by
  intro n post
  rw [execList,Act.finishCall,check_bind,Act.bind,check_bind,step]
  have restCost := tail n post
  rw [Act.finishCall,check_bind] at restCost
  rw [Nat.max_le,and_assoc]
  exact and_congr_right (fun _ => restCost)

end JsProof.Flow.Conditions.Depth
