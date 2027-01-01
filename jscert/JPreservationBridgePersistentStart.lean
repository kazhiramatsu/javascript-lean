import JPreservationBridgeMutableReceipt
import JPreservationPropertyFlip

/-!
Non-strict direct eval reuses the caller's variable environment. A
declaration may find a property left by an earlier call. Keep the exact
presence bit and initial value of the declaration, before any initializer.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

open Total.Heap
open Local (Parsed)
open Comparison.Mutable (Counter request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base : St} {src : E .t_string} {file : Prog} {out : Out} {p : Counter}
  {item : Objects.Value} {word : Values.Text}

def field (p : Counter) := GeneratorMeta.ascii p.name

structure Available (base : St) (p : Counter) : Prop where
  table : Table base
  safe : admits (field p) = true
  lookup : readOwn base.val root.val (.string (field p)) = none ∨
    ∃ v, Current base (field p) v

structure Binding (cfg : Input) (base : St) (p : Counter) (st : St)
    (hit : Bool) (old : Objects.Value) : Prop where
  prepare : Local.Prepare cfg base caller globalEnv p.key true false hit st
  frame : Frame base st root (field p)
  current : Current st (field p) old
  existing : hit = true → base = st
  fresh : hit = false → old = .undef
  previous : readOwn base.val root.val (.string (field p)) =
    if hit then some (.data old true true true) else none

theorem Available.bind (h : Available base p) :
    ∃ st hit old, Binding cfg base p st hit old := by
  rcases h.lookup with missing | ⟨old,current⟩
  · obtain ⟨q,prepared,frame,valid⟩ := h.table.introduce (cfg := cfg) (cx := caller)
      (strict := false) h.safe p.valid missing
    exact ⟨q,false,.undef,prepared,frame,valid,(fun bad => nomatch bad),fun _ => rfl,missing⟩
  · exact ⟨base,true,old,current.prepare,.refl h.table.state,current,
      fun _ => rfl,(fun bad => nomatch bad),current.found⟩

abbrev Entered (cfg : Input) (base : St) (p : Counter) (file : Prog) (st : St) :=
  Local.Entry cfg base caller false (Global.prepare file).val false
    (F.execution_ctx_lexical_env_1 caller) base caller globalEnv [p.key] false st

theorem Binding.enter {hit : Bool} (h : Binding cfg base p st hit item)
    (table : Table base) (bridge : Projects (Execution.Derives cfg))
    (bound : file.val = Series.top false p.raw) :
    Entered cfg base p file st := by
  have live := h.current.bound.place.live
  have vars := Local.Hoisted.cons h.prepare (Local.Hoisted.nil h.frame.state live)
  refine Local.Entry.reuse (Local.root_mode false) table.context
    ⟨p.declared bridge bound,?_,table.arguments_missing,vars⟩
  exact ⟨Global.globalLoc,F.nil_0,Global.variable_head (Global.entry_root false),
    Global.location,by rw [Global.nil_eq]; exact Catch.nil_ok⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
