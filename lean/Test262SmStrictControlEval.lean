import Test262SmStrictControlRead
import ObjectDeleteOperator
import Test262WithCaptureControl

/-!
The helper body is non-strict even when the calling test Script is strict. Direct eval of with can be rejected by the synthetic prefix. On success its temporary scope is restored. The result of Object() is a value, so deletion succeeds without running any delete or getter hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictControl
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)
open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)

open GeneratorMeta (num flag V)
abbrev World := WithCapture.State

def empty : WithCapture.Action := fun s => some (.normal none,s)

def boxState (s : World) : World :=
  let (id,h) := s.heap.allocate {}
  ⟨s.chain,{h with extra := WithCapture.remember s.heap.extra id (num 1)}⟩

def scopedRun := WithCapture.under (num 1) empty

theorem boxed (s : World) :
    scopedRun s = some (.normal (some .undef),boxState s) ∧
    (boxState s).heap.extra.boxes = (s.heap.nodes.length,num 1)::s.heap.extra.boxes ∧
    (boxState s).chain = s.chain := by
  have hit : scopedRun s = some (.normal (some .undef),boxState s) := rfl
  exact ⟨hit,rfl,WithCapture.restored hit⟩

-- In this projection slot 1 is Object.prototype. It is never inspected
-- by the with body. The Number box likewise has no property observations.
def ordinary : Object := {prototype := some 1}
def objectCall (s : World) := {s with heap := (s.heap.allocate ordinary).2}

def operand {E} : Deletion.Evaluation WithCapture.Memory E := fun h =>
  let (i,t) := h.allocate ordinary
  some (.normal (.value (.object i)),t)

theorem nonReference {E} (hooks : Deletion.Hooks WithCapture.Memory E)
    (strict : Bool) (s : World) :
    Deletion.Deletes hooks strict operand s.heap (.normal true,(objectCall s).heap) ∧
    (objectCall s).heap.node s.heap.nodes.length = some ordinary ∧
    s.heap.node s.heap.nodes.length = none ∧
    ∀ i o, s.heap.node i = some o → (objectCall s).heap.node i = some o :=
  ⟨Deletion.run_iff.mp rfl,s.heap.node_allocate _,s.heap.allocate_fresh ordinary,
    fun _ _ h => Heap.allocate_preserves h _⟩

def asEval : Form → Option (EvalResult.Decoded Term)
  | ⟨true,.top,.scoped⟩ => some .syntaxError
  | ⟨false,.top,.scoped⟩ => some (.body false .scoped)
  | ⟨strict,.top,.value⟩ => some (.body strict .value)
  | _ => none

theorem syntax_iff (f : Form) : asEval f = some .syntaxError ↔
    f.site = .top ∧ f.term = .scoped ∧ ¬ f.Legal := by
  obtain ⟨s,place,op⟩ := f
  cases place <;> cases op <;> cases s <;>
    simp only [asEval,Form.Legal,Site.effective,reduceCtorEq,Option.some.injEq,
      true_and,false_and,or_false,Bool.true_eq_false,not_false_eq_true,not_true_eq_false]

def evaluate : Bool → Bool → Term → World → Option (EvalResult.Completion × World)
  | true,false,.scoped,s => do
    let (.normal (some v),t) ← scopedRun s | none
    pure (.normal v,t)
  | true,_,.value,s => some (.normal (flag true),objectCall s)
  | _,_,_,_ => none

def engine : EvalResult.Engine Term World :=
  ⟨fun s => (analyze form s).bind asEval,evaluate⟩

def direct : EvalResult.Site := ⟨false,true⟩

def perform (s : Text) (w : World) :=
  EvalResult.perform engine true direct (.primitive (.text s)) w

def Performed (s : Text) (w : World) (c : EvalResult.Completion) (t : World) :=
  EvalResult.Performs engine true direct (.primitive (.text s)) w c t

theorem unsupported {s : Text} (missing : analyze form s = none) (w : World) :
    perform s w = none := by
  change ((analyze form s).bind asEval).bind _ = none
  rw [missing]; rfl

theorem disabled (s : Text) (w : World) :
    EvalResult.perform engine false direct (.primitive (.text s)) w = none := rfl

theorem performed {s w c t} (done : perform s w = some (c,t)) :
    Performed s w c t ∧ ∃ f, Decoded form s f ∧
      ((f = ⟨true,.top,.scoped⟩ ∧ c = .syntaxError ∧ t = w) ∨
       (f = ⟨false,.top,.scoped⟩ ∧ c = .normal .undef ∧ t = boxState w) ∨
       (f.site = .top ∧ f.term = .value ∧ c = .normal (flag true) ∧ t = objectCall w)) := by
  refine ⟨EvalResult.perform_iff.mp done,?_⟩
  cases h : analyze form s with
  | none => rw [unsupported h] at done; cases done
  | some f =>
    refine ⟨f,SmStrictSyntax.decoded_iff.mp h,?_⟩
    unfold perform EvalResult.perform at done
    change ((analyze form s).bind asEval).bind _ = _ at done
    rw [h] at done
    obtain ⟨strict,site,term⟩ := f
    cases site <;> cases term <;> cases strict <;> cases done
    · exact Or.inr (.inr ⟨rfl,rfl,rfl,rfl⟩)
    · exact Or.inr (.inr ⟨rfl,rfl,rfl,rfl⟩)
    · exact Or.inr (.inl ⟨rfl,rfl,rfl⟩)
    · exact Or.inl ⟨rfl,rfl,rfl⟩

end JsProof.Test262.SmStrictControl
