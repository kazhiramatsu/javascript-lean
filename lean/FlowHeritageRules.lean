import FlowConstructionRun
import FlowLexicalFacts
import FlowSuperAgreement

/-! Compositional rules for derived classes. A completed parent call
returns an object. Its initializers run with a fresh this binding at
entry or with the cell already filled by a previous parent call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Heritage
variable {sys : Machine} {m : Module} {s t u w z : World} {id target nt loc : Nat}
  {out : Reply} {args : List Val} {xs : List Expr} {a : Active} {err : Abrupt}
  {fn : Closure} {data : ClassData} {p : Action Val} {vs : Action (List Val)}

def initialized (s : World) (loc target : Nat) : World :=
  {s with heap := Env.replaceCell s.heap loc (.object target)}

theorem initialized_cell (empty : Module.entryAt s.heap.extra.cells loc = some none)
    (target : Nat) :
    Module.entryAt (initialized s loc target).heap.extra.cells loc = some (some (.object target)) :=
  Env.replaced (Env.entryBound empty) _

theorem current_after (empty : Module.entryAt s.heap.extra.cells loc = some none)
    (slot : Env.thisSlot s.frames = some loc) (target : Nat) :
    Env.current (initialized s loc target) = some (.ok (.object target)) := by
  rw [Env.current,show (initialized s loc target).frames = s.frames from rfl,slot]
  dsimp only
  rw [initialized_cell empty target]

theorem executeIn_iff {start : World → World} :
    Runs sys (executeIn start p) s out t ↔
      ∃ u, Runs sys p (start s) out u ∧ t = {s with heap := u.heap} := by
  rw [executeIn,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨r,u,body,restore⟩
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp restore))
    exact ⟨u,body,rfl⟩
  · rintro ⟨_,body,rfl⟩
    exact ⟨_,_,body,.read (.write .done)⟩

theorem call_rejected (dynamic : Module.callableAt m id = none)
    (found : closureAt s.heap id = some fn) (cls : fn.classData = some data)
    (cs : Contracts) (receiver : Val) (args : List Val) :
    Runs (guarded m cs) (.send (.invoke id receiver args)) s (.error .typeError) s := by
  apply (Runs.guarded_closure dynamic found).mpr
  refine ⟨fn.start args s.heap receiver,?_,rfl⟩
  rw [Closure.callCode,cls]
  exact .done

theorem base_iff (dynamic : Module.callableAt m id = none)
    (found : closureAt s.heap id = some fn) (cls : fn.mode = .classCtor data)
    (baseClass : data.derived = false) {cs : Contracts} :
    Runs (guarded m cs) (.send (.enterNew id target nt args)) s out t ↔
      ∃ u, Runs (guarded m cs) (Act.bind (.send (.fields id target false))
        fun _ => Act.finishCall (execList m fn.body))
        (baseStart fn data.prototype target nt args s) out u ∧ t = {s with heap := u.heap} := by
  obtain ⟨missing,native⟩ := Module.dynamic dynamic
  rw [Runs.send_iff]
  change permit m cs (.enterNew id target nt args) s ∧
    Runs (guarded m cs) (expand m (.enterNew id target nt args)) s out t ↔ _
  rw [permit,missing,and_iff_right trivial,expand,Construction.initializeBody,missing]
  dsimp only
  rw [Runs.read_iff,native,found]
  dsimp only
  rw [cls]
  dsimp only
  rw [baseClass]
  exact executeIn_iff

theorem derived_iff (dynamic : Module.nativeAt m id = none)
    (found : closureAt s.heap id = some fn)
    (cls : fn.classData = some data) (child : data.derived = true)
    (explicit : data.automatic = false) {cs : Contracts} :
    Runs (guarded m cs) (.send (.derived id nt args)) s out t ↔
      ∃ u, Runs (guarded m cs) (Act.bind (Act.finishCall (execList m fn.body)) finishDerived)
        (derivedStart fn id data.prototype nt args s) out u ∧ t = {s with heap := u.heap} := by
  rw [Runs.send_iff,and_iff_right (show (guarded m cs).permit (.derived id nt args) s from trivial)]
  change Runs _ (derived m id nt args) _ _ _ ↔ _
  rw [derived,dynamic]
  change Runs _ (derivedClosure m id nt args) _ _ _ ↔ _
  rw [derivedClosure,Runs.read_iff,found]
  dsimp only
  rw [cls]
  dsimp only
  rw [child,explicit]
  exact executeIn_iff

theorem automatic_iff (dynamic : Module.nativeAt m id = none)
    (found : closureAt s.heap id = some fn)
    (cls : fn.classData = some data) (child : data.derived = true)
    (auto : data.automatic = true) {cs : Contracts} :
    Runs (guarded m cs) (.send (.derived id nt args)) s out t ↔
      Runs (guarded m cs) (forward m id nt args) s out t := by
  rw [Runs.send_iff,and_iff_right (show (guarded m cs).permit (.derived id nt args) s from trivial)]
  change Runs _ (derived m id nt args) _ _ _ ↔ _
  rw [derived,dynamic]
  change Runs _ (derivedClosure m id nt args) _ _ _ ↔ _
  rw [derivedClosure,Runs.read_iff,found]
  dsimp only
  rw [cls]
  dsimp only
  rw [child,auto]
  rfl

theorem super_iff (found : active s = some a) :
    Runs sys (callSuper m vs) s out t ↔
      Follows sys s vs (fun actual u => Follows sys u (construct m a.target actual a.parent)
        (fun v w r z => Runs sys (bindReceiver a.id a.location v) w r z)) out t := by
  rw [callSuper,Runs.read_iff,found]
  exact Runs.then_iff fun _ _ _ _ => Runs.then_iff fun _ _ _ _ => Iff.rfl

theorem expression_iff :
    Runs sys (eval m (.superCall xs)) s out t ↔ Runs sys (callSuper m (arguments m xs)) s out t := by
  rw [eval,evaluate,Runs.force_value_iff]

theorem argument_error (found : active s = some a)
    (failed : Runs sys vs s (.error err) t) :
    Runs sys (callSuper m vs) s (.error err) t :=
  (super_iff found).mpr (.inl ⟨_,failed,rfl⟩)

theorem duplicate (found : active s = some a)
    (values : Runs sys vs s (.ok args) u)
    (parent : Runs sys (construct m a.target args a.parent) u (.ok (.object target)) t)
    {old : Val} (full : Module.entryAt t.heap.extra.cells a.location = some (some old)) :
    Runs sys (callSuper m vs) s (.error .referenceError) t := by
  refine (super_iff found).mpr (.inr ⟨_,_,values,.inr ⟨_,_,parent,?_⟩⟩)
  dsimp only
  rw [bindReceiver,Runs.read_iff,full]
  exact .done

/-- The parent can substitute any object. The field initializer receives
that exact address after the binding write. Its final heap survives a throw. -/
theorem installed (found : active s = some a)
    (values : Runs sys vs s (.ok args) u)
    (parent : Runs sys (construct m a.target args a.parent) u (.ok (.object target)) w)
    (empty : Module.entryAt w.heap.extra.cells a.location = some none)
    (steps : Runs sys (initFields a.id target false) (initialized w a.location target) out t) :
    Runs sys (callSuper m vs) s out t := by
  refine (super_iff found).mpr (.inr ⟨_,_,values,.inr ⟨_,_,parent,?_⟩⟩)
  dsimp only
  rw [bindReceiver,Runs.read_iff,empty]
  exact .write steps

theorem initializer_error (found : active s = some a)
    (values : Runs sys vs s (.ok args) u)
    (parent : Runs sys (construct m a.target args a.parent) u (.ok (.object target)) w)
    (empty : Module.entryAt w.heap.extra.cells a.location = some none)
    (failure : Runs sys (.send (.fields a.id target false)) (initialized w a.location target)
      (.error err) t) :
    Runs sys (callSuper m vs) s (.error err) t :=
  installed found values parent empty failure.aborted

end JsProof.Flow.Heritage
