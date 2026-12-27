import Test262DataViewResizeArguments

/-! Execute the prepared access. A rejected attempt and a read retain
the post-resize block. A successful write records exactly one update,
with undefined as the JavaScript return. NaN payload choices are outside
this bounded literal grammar. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewResize
open Objects DataViews Resizable TypedArrayBrands

inductive Effect where
  | failed (reason : Failure)
  | read (value : V)
  | write (update : Update)
  deriving Repr, Lean.ToExpr

def Effect.reply : Effect → Except DataViews.Error V
  | .failed reason => .error reason.error
  | .read v => .ok v
  | .write _ => .ok .undef

def Effect.commit (b : Block) : Effect → Block
  | .write w => {b with data := w.span.write w.word b.data}
  | _ => b

def perform (b : Block) (a : Access) : Option Effect :=
  if a.op.write then
    a.update.bind fun w => if w.variableNaN then none else some (.write w)
  else some (.read (a.op.format.decode (a.span.read b.data)))

inductive Performed (b : Block) (a : Access) : Effect → Prop where
  | read : a.op.write = false →
      Performed b a (.read (a.op.format.decode (a.span.read b.data)))
  | write : a.update = some w → w.variableNaN = false → w.Valid →
      Stores w.span w.word b.data ((Effect.write w).commit b).data → Performed b a (.write w)

variable {b : Block} {a : Access} {e : Effect} {s : Setup} {c : Call}

theorem perform_iff : perform b a = some e ↔ Performed b a e := by
  rw [perform]
  constructor
  · intro run
    cases set : a.op.write with
    | false => rw [set] at run;cases run;exact .read set
    | true =>
      rw [set,ite_eq_left rfl,Assign.bind_some_iff] at run
      obtain ⟨w,seen,same⟩ := run
      cases nan : w.variableNaN with
      | true => rw [nan] at same;cases same
      | false =>
        rw [nan] at same
        cases same
        exact .write seen nan (Access.updated seen).2.2.2.1 (w.span.stores _ _)
  · intro done
    cases done with
    | read normal => rw [normal];rfl
    | write seen clean _ _ =>
      rw [(Access.updated seen).1,ite_eq_left rfl,seen]
      dsimp only [Option.bind]
      rw [clean];rfl

def execute (s : Setup) (b : Block) (c : Call) : Option Effect :=
  match c.ready s b with
  | (.error why,_) => some (.failed why)
  | (.ok a,_) => perform b a

inductive Executes (s : Setup) (b : Block) (c : Call) : Effect → Prop where
  | reject : c.Prepared s b (.error why) → Executes s b c (.failed why)
  | ready {u : Access} {out : Effect} : c.Prepared s b (.ok u) → Performed b u out → Executes s b c out

theorem execute_iff : execute s b c = some e ↔ Executes s b c e := by
  rw [execute]
  constructor
  · intro run
    cases step : c.ready s b with
    | mk result state =>
      cases state
      cases result with
      | error reason =>
        rw [step] at run;cases run
        exact .reject (Call.ready_iff.mp step)
      | ok access =>
        rw [step] at run
        exact .ready (Call.ready_iff.mp step) (perform_iff.mp run)
  · intro done
    cases done with
    | reject failure => rw [Call.ready_iff.mpr failure]
    | ready ok performed => rw [Call.ready_iff.mpr ok];exact perform_iff.mpr performed

theorem Executes.unique (x : Executes s b c e) (y : Executes s b c other) : e = other :=
  Option.some.inj ((execute_iff.mpr x).symm.trans (execute_iff.mpr y))

theorem Executes.recovered {w : Update} (done : Executes s b c (.write w)) :
    w.span.read ((Effect.write w).commit b).data = w.word ∧
    (Effect.write w).reply = .ok .undef := by
  cases done with
  | ready _ performed =>
    cases performed with
    | write _ _ valid stored => exact ⟨stored.recovered.trans (Nat.mod_eq_of_lt valid.2.1),rfl⟩

theorem Executes.rejected {reason : Failure} (_ : Executes s b c (.failed reason)) :
    (Effect.failed reason).commit b = b := rfl

end JsProof.Test262.DataViewResize
