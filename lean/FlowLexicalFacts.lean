import FlowSharing
import FlowSteps
import FlowUpdates

/-!
Uninitialized lexical bindings. A reservation shadows outer names even
during evaluation of its own initializer. A closure may retain the cell
before the reader can observe a value there.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow

variable {sys : Machine} {m : Module} {s t u : World}
  {name : String} {i : Nat} {v : Val} {e : Expr} {w : Bool} {frame : Frame}
  {fs : List Frame}

def Env.reserve (s : World) (frame : Frame) (fs : List Frame) (w : Bool) (name : String) : World :=
  let vs := s.heap.extra.cells
  let h := {s.heap with extra := {s.heap.extra with cells := vs ++ [none]}}
  {s with heap := h,frames := (⟨name,.shared vs.length,w⟩ :: frame) :: fs}

theorem Runs.reserve (w : Bool) (x : String) (frames : s.frames = frame :: fs) :
    Runs sys (exec m (.reserve w x)) s (.ok ()) (Env.reserve s frame fs w x) := by
  rw [exec,Act.reserve,Runs.read_iff,frames]
  exact .write .done

theorem Env.before_init (s : World) (frame : Frame) (fs : List Frame) (w : Bool) (x : String) :
    Module.reference m (reserve s frame fs w x) x = some none := by
  rw [Module.reference]
  have same : (x == x) = true := by
    change @decide _ (String.decEq x x) = true
    exact @decide_eq_true _ (String.decEq x x) rfl
  simp only [reserve,find,List.find?_cons,same,read]
  exact newest _ none

theorem Runs.before_init (early : Module.reference m s name = some none) :
    Runs sys (eval m (.ident name)) s (.error .referenceError) s := by
  change Runs sys (Act.localValue m name) s _ s
  rw [Act.localValue,Runs.read_iff,early]
  exact .done

theorem Runs.before_write {x}
    (found : Env.find name s.frames = some ⟨x,.shared i,w⟩)
    (early : Module.entryAt s.heap.extra.cells i = some none) (value : Val) :
    Runs sys (Act.assignLocal name value) s (.error .referenceError) s := by
  rw [Act.assignLocal,Runs.read_iff,Env.assignment,found]
  dsimp only [Env.read]
  rw [early]
  exact .done

theorem Runs.before_assign {x}
    (rhs : Runs sys (eval m e) s (.ok v) t)
    (found : Env.find name t.frames = some ⟨x,.shared i,w⟩)
    (early : Module.entryAt t.heap.extra.cells i = some none) :
    Runs sys (eval m (.assign (.ident name) e)) s (.error .referenceError) t := by
  refine Runs.evalOperand (lhs := .ident name) (ref := .localVar name)
    (k := fun ref => assignment m ref (eval m e)) (by rw [evaluate]; rfl) .done ?_
  exact rhs.thenDo (Runs.before_write found early v)

theorem Runs.initLexical {x}
    (rhs : Runs sys (eval m e) s (.ok v) t)
    (frames : t.frames = frame :: fs)
    (found : frame.find? (fun c => c.name == name) = some ⟨x,.shared i,w⟩)
    (early : Module.entryAt t.heap.extra.cells i = some none) :
    Runs sys (exec m (.initLexical name e)) s (.ok ())
      {t with heap := Env.replaceCell t.heap i v} := by
  rw [exec]
  apply rhs.thenDo
  rw [Act.initLexical,Runs.read_iff,frames]
  dsimp only
  rw [found]
  dsimp only
  rw [early]
  exact .write .done

theorem Env.entryBound {cells : CellStore} {a}
    (found : Module.entryAt cells i = some a) : i < cells.length := by
  induction cells generalizing i with
  | nil => cases found
  | cons c cs ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (ih found)

/-- An observer can be in a different lexical environment, including one
saved before initialization. It sees the initialized value at the same slot. -/
theorem Closure.after_init {observer : World} {x}
    (found : Env.find name observer.frames = some ⟨x,.shared i,w⟩)
    (early : Module.entryAt t.heap.extra.cells i = some none) (value : Val) :
    Module.lookup m {observer with heap := Env.replaceCell t.heap i value} name = some value :=
  Closure.read_write (s := t) found (Env.entryBound early) value

theorem Runs.starting {stmt rest out}
    (step : Runs sys (exec m stmt) s (.ok ()) t)
    (next : Runs sys (Act.finishCall (execList m rest)) t out u) :
    Runs sys (Act.finishCall (execList m (stmt :: rest))) s out u := by
  obtain ⟨r,z,tail,finish⟩ := Runs.bind_iff.mp next
  exact (step.sequence tail).bind finish

end JsProof.Flow
