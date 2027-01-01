import FlowAssignExprArithmetic
import ObjectUpdate

/-! Prefix and postfix updates. Resolve once and read the saved
    reference. Convert before arithmetic, write to the original
    reference and choose the expression value only after success. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.UpdateExpr
open Objects (Heap)
open Objects.Update (Actions Operation)
open ObjectEffect (Code next lift chain atomic)
open Effect (Implements)

structure Parts (S Q R L Ref : Type) where
  resolve : Code S Q R L
  read : L → Code S Q R (Ref × Objects.Value)
  convert : Objects.Value → Code S Q R Objects.Value
  write : Ref → Objects.Value → Code S Q R Unit

structure Matches {S Q R L Ref : Type} (sys : System (Heap S) Q R) (a : Actions S L Ref)
    (p : Parts S Q R L Ref) : Prop where
  resolve : Implements sys p.resolve a.resolve
  read : ∀ l, Implements sys (p.read l) (fun h => a.read h l)
  convert : ∀ v, Implements sys (p.convert v) (fun h => Objects.Update.toNumeric a h v)
  write : ∀ r x, Implements sys (p.write r x) (fun h => a.write h r x)

variable {S Q R L Ref : Type} {sys : System (Heap S) Q R}
  {a : Actions S L Ref} {p : Parts S Q R L Ref} {op : Operation}
  {h t : Heap S} {result : Objects.Completion Objects.Value}

def commit (a : Actions S L Ref) (p : Parts S Q R L Ref)
    (op : Operation) (ref : Ref) (old : Objects.Value) : Code S Q R Objects.Value :=
  match Objects.Update.adjust a.sum op.dir old with
  | none => .blocked "unsupported update arithmetic"
  | some new => next (p.write ref new) fun _ => .done (.normal (op.returned old new))

def compile (a : Actions S L Ref) (p : Parts S Q R L Ref) (op : Operation) :
    Code S Q R Objects.Value :=
  next p.resolve fun l =>
  next (p.read l) fun pair =>
  next (p.convert pair.2) (commit a p op pair.1)

theorem committed (ok : Matches sys a p) (ref old) :
    Implements sys (commit a p op ref old) (fun h => Objects.Update.commit a op h ref old) := by
  intro s c t
  dsimp only [commit,Objects.Update.commit]
  cases Objects.Update.adjust a.sum op.dir old with
  | none => exact Implements.blocked _
  | some new =>
    exact chain (ok.write ref new)
      (g := fun _ u => some (.normal (op.returned old new),u)) (fun _ => Implements.done _)

theorem compiled (ok : Matches sys a p) :
    Implements sys (compile a p op) (Objects.Update.run a op) := by
  unfold compile Objects.Update.run
  apply chain ok.resolve
  intro left
  apply chain (ok.read left)
  intro pair
  exact chain (ok.convert pair.2) (committed ok pair.1)

theorem compile_iff (ok : Matches sys a p) :
    Runs sys (compile a p op) h result t ↔ Objects.Update.Executes a op h (result,t) :=
  (compiled ok).trans Objects.Update.run_iff

def parts (a : Actions S L Ref) : Parts S Q R L Ref where
  resolve := lift a.resolve
  read l := lift fun h => a.read h l
  convert := AssignExpr.convert a.arithmetic .sub
  write ref x := lift fun h => a.write h ref x

theorem matches_parts : Matches sys a (parts a) :=
  ⟨atomic _,fun _ => atomic _,fun _ => AssignExpr.converted,fun _ _ => atomic _⟩

theorem trace_iff {e : Expansion (Heap S) Q R} (ok : Matches (plain e) a p) :
    VM.Trace e (VM.start (compile a p op) h) (VM.start (.done result) t) ↔
      Objects.Update.Executes a op h (result,t) :=
  VM.execution_iff.trans (compile_iff ok)

end JsProof.Flow.UpdateExpr
