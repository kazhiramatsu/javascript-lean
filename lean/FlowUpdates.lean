import FlowDynamic

/-!
The reference, not its value, crosses the state-changing parts of an
assignment. An old value can come from a getter and the write can enter
another function. Abrupt exits retain exactly the effects already performed.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow

variable {A B : Type} {sys : Machine} {m : Module} {s t u z w : World}
  {e f lhs rhs : Expr} {ref : Reference} {x y v old new value : Val}
  {b keep : Bool} {op : Binary} {out : Reply} {err : Abrupt}

theorem Runs.aborted {p : Action A} {k : A → Action B}
    (bad : Runs sys p s (.error err) t) :
    Runs sys (Act.bind p k) s (.error err) t := by
  unfold Act.bind
  exact bad.bind .done

theorem Runs.indexRef (base : Runs sys (eval m e) s (.ok x) u)
    (name : Runs sys (eval m f) u (.ok y) t) :
    Runs sys (evaluate m (.index e f)) s (.ok (.ref (.member x y))) t := by
  rw [evaluate]
  exact base.thenDo (name.thenDo .done)

/-- Convert a read or write result to an rvalue. Neither the original
receiver nor a continuation survives an exception here. -/
theorem Runs.evalOperand {k : Operand → Action Val}
    (form : evaluate m e = Act.bind (evaluate m lhs) (fun r => JsProof.Flow.rvalue (k r)))
    (target : Runs sys (evaluate m lhs) s (.ok (.ref ref)) u)
    (step : Runs sys (k (.ref ref)) u out t) :
    Runs sys (eval m e) s out t := by
  cases out with
  | ok v =>
    apply Runs.value
    rw [form]
    exact target.thenDo step.rvalue
  | error err =>
    rw [eval,force,form]
    apply Runs.aborted
    apply target.thenDo
    exact step.aborted

theorem Runs.modify {raw : Reference} {a : World}
    (target : Runs sys (evaluate m lhs) s (.ok (.ref raw)) a)
    (fixed : Runs sys (pin m raw) a (.ok ref) u)
    (read : Runs sys (Act.read m ref) u (.ok x) z)
    (strict : shortCircuit op x = none)
    (right : Runs sys (eval m rhs) z (.ok y) w)
    (result : primitiveBinary op x y = some (.ok v))
    (write : Runs sys (Act.write m ref v) w out t) :
    Runs sys (eval m (.modify op lhs rhs)) s out t := by
  refine Runs.evalOperand (k := fun r => compound m r op (eval m rhs))
    (by rw [evaluate]; rfl) target ?_
  rw [compound]
  apply fixed.thenDo
  apply read.thenDo
  rw [replaceValue,strict]
  apply right.thenDo
  rw [SourceConversion.binaryOp,result]
  exact Runs.thenDo Runs.done write

theorem Runs.skipWrite {raw : Reference} {a : World}
    (target : Runs sys (evaluate m lhs) s (.ok (.ref raw)) a)
    (fixed : Runs sys (pin m raw) a (.ok ref) u)
    (read : Runs sys (Act.read m ref) u (.ok x) t)
    (skip : shortCircuit op x = some false) :
    Runs sys (eval m (.modify op lhs rhs)) s (.ok x) t := by
  refine Runs.evalOperand (k := fun r => compound m r op (eval m rhs))
    (by rw [evaluate]; rfl) target ?_
  rw [compound]
  apply fixed.thenDo
  apply read.thenDo
  rw [replaceValue,skip]
  exact .done

theorem Runs.logicalWrite {raw : Reference} {a : World}
    (target : Runs sys (evaluate m lhs) s (.ok (.ref raw)) a)
    (fixed : Runs sys (pin m raw) a (.ok ref) u)
    (read : Runs sys (Act.read m ref) u (.ok x) z)
    (take : shortCircuit op x = some true)
    (right : Runs sys (eval m rhs) z (.ok v) w)
    (write : Runs sys (Act.write m ref v) w out t) :
    Runs sys (eval m (.modify op lhs rhs)) s out t := by
  refine Runs.evalOperand (k := fun r => compound m r op (eval m rhs))
    (by rw [evaluate]; rfl) target ?_
  rw [compound]
  apply fixed.thenDo
  apply read.thenDo
  rw [replaceValue,take]
  exact right.thenDo write

theorem Runs.updateStep {raw : Reference} {a : World}
    (target : Runs sys (evaluate m lhs) s (.ok (.ref raw)) a)
    (fixed : Runs sys (pin m raw) a (.ok ref) u)
    (read : Runs sys (Act.read m ref) u (.ok x) z)
    (convert : numericValue x = some (.ok old))
    (computed : incremented b old = some (.ok new))
    (write : Runs sys (Act.write m ref new) z out t) :
    Runs sys (eval m (.update b keep lhs)) s
      (out.map fun _ => if keep then old else new) t := by
  refine Runs.evalOperand (k := fun r => update m r b keep)
    (by rw [evaluate]) target ?_
  rw [update]
  apply fixed.thenDo
  apply read.thenDo
  rw [SourceConversion.numberOf,convert]
  apply Runs.thenDo Runs.done
  apply (Runs.lift computed).thenDo
  cases out with
  | ok _ => exact write.thenDo .done
  | error _ => exact write.aborted

theorem Runs.updateBig {raw : Reference} {a : World}
    (target : Runs sys (evaluate m lhs) s (.ok (.ref raw)) a)
    (fixed : Runs sys (pin m raw) a (.ok ref) u)
    {n : Int} (read : Runs sys (Act.read m ref) u (.ok (big n)) z)
    (write : Runs sys (Act.write m ref (big (if b then n+1 else n-1))) z (.ok v) t) :
    Runs sys (eval m (.update b keep lhs)) s
      (.ok (if keep then big n else big (if b then n+1 else n-1))) t :=
  target.updateStep fixed read rfl (incremented_big b n) write

theorem Runs.updateGetterError {raw : Reference} {a : World}
    (target : Runs sys (evaluate m lhs) s (.ok (.ref raw)) a)
    (fixed : Runs sys (pin m raw) a (.ok ref) u)
    (read : Runs sys (Act.read m ref) u (.error err) t) :
    Runs sys (eval m (.update b keep lhs)) s (.error err) t := by
  refine Runs.evalOperand (k := fun r => update m r b keep)
    (by rw [evaluate]) target ?_
  rw [update]
  apply fixed.thenDo
  exact read.aborted

theorem Runs.symbolUpdate {raw : Reference} {a : World}
    (target : Runs sys (evaluate m lhs) s (.ok (.ref raw)) a)
    (fixed : Runs sys (pin m raw) a (.ok ref) u)
    {i : Nat} (read : Runs sys (Act.read m ref) u (.ok (.symbol i)) t) :
    Runs sys (eval m (.update b keep lhs)) s (.error .typeError) t := by
  refine Runs.evalOperand (k := fun r => update m r b keep)
    (by rw [evaluate]) target ?_
  rw [update]
  apply fixed.thenDo
  exact read.thenDo .done

end JsProof.Flow
