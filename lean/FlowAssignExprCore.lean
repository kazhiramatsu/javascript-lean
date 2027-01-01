import FlowObjectEffect

/-!
Compound and logical assignment on the Flow machine. Each operation can be
a plan of its own, including the RHS. Only one resolve is performed, and
the reference returned by GetValue is held until the last write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Flow.AssignExpr
open Objects
open Objects.Compound (Operator Binary Actions)
open ObjectEffect (Code next lift chain atomic)
open Effect (Implements)

structure Parts (S Q R L Ref : Type) where
  resolve : Code S Q R L
  read : L → Code S Q R (Ref × Objects.Value)
  rhs : Option Values.Text → Code S Q R Objects.Value
  apply : Binary → Objects.Value → Objects.Value → Code S Q R Objects.Value
  write : Ref → Objects.Value → Code S Q R Unit

variable {S Q R L Ref : Type} {sys : System (Heap S) Q R}
  {a : Actions S L Ref} {p : Parts S Q R L Ref}
  {op : Operator} {ref : Ref} {v old right : Objects.Value}
  {h t : Heap S} {result : Objects.Completion Objects.Value}

structure Matches (sys : System (Heap S) Q R) (a : Actions S L Ref)
    (p : Parts S Q R L Ref) : Prop where
  resolve : Implements sys p.resolve a.resolve
  read : ∀ l, Implements sys (p.read l) (fun h => a.read h l)
  rhs : ∀ hint, Implements sys (p.rhs hint) (fun h => a.rhs h hint)
  apply : ∀ b x y, Implements sys (p.apply b x y) (fun h => a.apply h b x y)
  write : ∀ r x, Implements sys (p.write r x) (fun h => a.write h r x)

def store (p : Parts S Q R L Ref) (r : Ref) (v : Objects.Value) : Code S Q R Objects.Value :=
  next (p.write r v) fun _ => .done (.normal v)

def update (p : Parts S Q R L Ref) (r : Ref) (old right : Objects.Value) :
    Operator → Code S Q R Objects.Value
  | .binary b => next (p.apply b old right) (store p r)
  | _ => store p r right

def proceed (a : Actions S L Ref) (p : Parts S Q R L Ref)
    (op : Operator) (r : Ref) (old : Objects.Value) : Code S Q R Objects.Value :=
  if op.skip old then .done (.normal old)
  else next (p.rhs (Compound.name a r op)) fun right => update p r old right op

def compile (a : Actions S L Ref) (p : Parts S Q R L Ref) (op : Operator) : Code S Q R Objects.Value :=
  next p.resolve fun l =>
    next (p.read l) fun pair => proceed a p op pair.1 pair.2

theorem stored (ok : Matches sys a p) :
    Implements sys (store p ref v) (fun h => Compound.store a h ref v) := by
  unfold store Compound.store
  apply chain (ok.write _ _)
  intro _
  exact Implements.done _

theorem updated (ok : Matches sys a p) :
    Implements sys (update p ref old right op) (fun h => Compound.update a op h ref old right) := by
  cases op with
  | binary b =>
    exact chain (ok.apply b old right) (fun _ => stored ok)
  | _ => exact stored ok

theorem continued (ok : Matches sys a p) :
    Implements sys (proceed a p op ref old) (fun h => Compound.proceed a op h ref old) := by
  intro h v t
  dsimp only
  rw [proceed,Compound.proceed]
  split
  · exact Implements.done _
  · exact chain (ok.rhs _) (fun _ => updated ok)

theorem compiled (ok : Matches sys a p) :
    Implements sys (compile a p op) (Compound.run a op) := by
  unfold compile Compound.run
  apply chain ok.resolve
  intro l
  apply chain (ok.read l)
  intro _
  exact continued ok

theorem compile_iff (ok : Matches sys a p) :
    Runs sys (compile a p op) h result t ↔ Compound.Executes a op h (result,t) :=
  (compiled ok).trans Compound.run_iff

theorem trace_iff {e : Expansion (Heap S) Q R} (ok : Matches (plain e) a p) :
    VM.Trace e (VM.start (compile a p op) h) (VM.start (.done result) t) ↔
    Compound.Executes a op h (result,t) :=
  VM.execution_iff.trans (compile_iff ok)

def parts (a : Actions S L Ref) : Parts S Q R L Ref where
  resolve := lift a.resolve
  read l := lift fun h => a.read h l
  rhs hint := lift fun h => a.rhs h hint
  apply b x y := lift fun h => a.apply h b x y
  write r v := lift fun h => a.write h r v

theorem matches_parts : Matches sys a (parts a) :=
  ⟨atomic _,fun _ => atomic _,fun _ => atomic _,fun _ _ _ => atomic _,fun _ _ => atomic _⟩

def run (a : Actions S L Ref) (op : Operator) : Code S Q R Objects.Value :=
  compile a (parts a) op

theorem run_iff : Runs sys (run a op) h result t ↔ Compound.Executes a op h (result,t) :=
  compile_iff matches_parts


/-- Even arbitrary replacement RHS, conversion and write plans are irrelevant
    on a skipped path. The heap after GetValue is the final heap. -/
theorem skipped {l : L} {u : Heap S}
    (resolve : Runs sys p.resolve h (.normal l) u)
    (read : Runs sys (p.read l) u (.normal (ref,old)) t)
    (skip : op.skip old = true) :
    Runs sys (compile a p op) h (.normal old) t := by
  apply Runs.bind_iff.mpr
  refine ⟨_,_,resolve,?_⟩
  apply Runs.bind_iff.mpr
  refine ⟨_,_,read,?_⟩
  change Runs sys (proceed a p op ref old) _ _ _
  rw [proceed,skip]
  exact .done

theorem read_throws {l : L} {u : Heap S}
    (resolve : Runs sys p.resolve h (.normal l) u)
    (read : Runs sys (p.read l) u (.throwValue v) t) :
    Runs sys (compile a p op) h (.throwValue v) t :=
  Runs.bind_iff.mpr ⟨_,_,resolve,Runs.bind_iff.mpr ⟨_,_,read,.done⟩⟩

theorem rhs_throws {l : L} {u z : Heap S}
    (resolve : Runs sys p.resolve h (.normal l) u)
    (read : Runs sys (p.read l) u (.normal (ref,old)) z)
    (take : op.skip old = false)
    (failed : Runs sys (p.rhs (Compound.name a ref op)) z (.throwValue v) t) :
    Runs sys (compile a p op) h (.throwValue v) t := by
  apply Runs.bind_iff.mpr
  refine ⟨_,_,resolve,?_⟩
  apply Runs.bind_iff.mpr
  refine ⟨_,_,read,?_⟩
  change Runs sys (proceed a p op ref old) _ _ _
  rw [proceed,take]
  exact Runs.bind_iff.mpr ⟨_,_,failed,.done⟩

end JsProof.Flow.AssignExpr
