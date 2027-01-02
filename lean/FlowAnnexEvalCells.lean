import FlowLinearComponent
import FlowLinearOptional
import FlowLinearChange
import Test262AnnexEvalEnvironment

/-!
Shared state and global operations for the restricted Annex B scripts.
The ES5 split between declaration instantiation and execution follows
JsInterpreter.v entering_eval_code and run_eval (1948–1989), with the
continuation boundary in JsCorrectness.v entering_eval_code_correct and
run_eval_correct. The ES2025 additional declarations and block copies
are separate steps. A writable own data cell preserves all attributes.
There are no inherited setters or global lexical cells in this projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexEvalComposition
open Objects Flow.Linear
open GeneratorMeta (num str key)
open AnnexEval (V State Home Name Route Slot Literal Probe Command Block Test Source)
variable {p : AnnexEval.Program} {home : Home} {flag strict : Bool} {x : Name} {v : V}
  {i : ObjectId} {s t u : State} {b : Literal} {block : Block} {q : Probe} {cmd : Command}
  {cs xs ys : AnnexEval.Code} {names : List Name}
  {prior value : Option V} {route : Route}


abbrev Trace {S A : Type} (action : Code S A) (s : S) (value : A) (t : S) :=
  Flow.VM.Trace expansion (Flow.VM.start action s) (Flow.VM.start (.done value) t)

theorem bind_iff {S A B : Type} {a : Code S A} {k : A → Code S B} {s t : S} {v : B} :
    Trace (a.bind k) s v t ↔ ∃ x m, Trace a s x m ∧ Trace (k x) m v t := by
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Flow.VM.execution_iff.symm Flow.VM.execution_iff.symm

theorem then_iff {S A : Type} {a : Code S Unit} {k : Code S A} {s t : S} {v : A} :
    Trace (a.bind fun _ => k) s v t ↔ ∃ m, Trace a s () m ∧ Trace k m v t := by
  rw [bind_iff]
  constructor
  · rintro ⟨⟨⟩,m,first,last⟩;exact ⟨m,first,last⟩
  · rintro ⟨m,first,last⟩;exact ⟨(),m,first,last⟩

theorem done_iff {S A : Type} {a v : A} {s t : S} :
    Trace (.done a) s v t ↔ a = v ∧ s = t :=
  Flow.VM.execution_iff.trans Flow.Runs.done_iff

theorem unique {S A : Type} {a : Code S A} {v w : A} {s t u : S}
    (left : Trace a s v t) (right : Trace a s w u) : v = w ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((trace_iff.mp left).symm.trans (trace_iff.mp right)))

def globals : Projection Object State :=
  projection State.globals (fun s o => {s with globals := o})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def declare (k : Key) (deletable : Bool) : Code Object Unit :=
  .read fun g =>
    match g.own k with
    | some _ => .done ()
    | none => insist g.extensible (.write (g.put k (.data .undef true true deletable)) (.done ()))

theorem declare_eq (k : Key) (flag : Bool) (g : Object) :
    store (declare k flag) g = LexicalDynamic.declare g k flag := by
  rw [declare,store_read,LexicalDynamic.declare]
  cases g.own k with
  | some => rfl
  | none => cases g.extensible <;> rfl

def overwrite (x : String) (v : V) : Code Object Unit :=
  .read fun g =>
    match g.own (key x) with
    | some (.data _ true e c) => .write (g.put (key x) (.data v true e c)) (.done ())
    | _ => .blocked "missing or non-writable global"

theorem overwrite_eq (x : String) (v : V) (g : Object) :
    store (overwrite x v) g = AnnexEval.overwrite g x v := by
  rw [overwrite,store_read,AnnexEval.overwrite,LexicalDynamic.put]
  cases g.own (key x) with
  | none => rfl
  | some d =>
    cases d with
    | accessor => rfl
    | data _ w => cases w <;> rfl

theorem overwrite_iff {g t : Object} {x : String} :
    Trace (overwrite x v) g () t ↔
      ∃ old e c, g.own (key x) = some (.data old true e c) ∧
        t = g.put (key x) (.data v true e c) := by
  rw [Trace,store_trace,overwrite_eq,AnnexEval.overwrite_iff]

theorem lift_store {S W : Type} (l : Projection S W) (act : Code S Unit) (w : W) :
    store (l.lift id act) w = (store act (l.view w)).map (l.put w) := by
  rw [store,lift_eq,store_effect]
  cases store act (l.view w) <;> rfl

end JsProof.Test262.AnnexEvalComposition
