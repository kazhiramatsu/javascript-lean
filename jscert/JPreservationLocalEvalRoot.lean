import JPreservationLocalEvalCall
import JPreservationSeriesCaught

/-!
Initial direct eval, for a script containing no variable declarations.
Strict code starts at a fresh lexical environment. Sloppy code shares
the global environment and resolves "arguments" there, including the
prototype search. No assumptions about the result of that search.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post next : St} {xs : List T} {bit : Bool}
  {env : E .t_env_loc}
open Script.Global (nil_eq six variables_empty false_bit bit_out)

open Script.Global (arguments spelling atom_clean text_clean functions_empty seven eight)
variable {p : T} {program : E .t_prog} {tail : E (.seq .t_env_loc)}

variable {frame : St} {inner : Ctx} {lex : Path} {text : E .t_string}
variable {c : T}
variable {caller hit : Bool} {src : E .t_string} {task : Expression}

variable {direct : E .t_bool}

variable {r q : T} {record : E .t_res} {word : E .t_value}

variable {items : List T}

open Script (Prog)
open Script.Global (entry entry_context prepare globalLoc globalEnv_clean)
open Script.Series (Ready Entries top)
variable {file : Prog}

theorem root_mode (strict : Bool) : (entry strict).val.atN 3 = flag strict := by
  change (F.execution_ctx_initial_1 (Branch.bit strict)).val.atN 3 = _
  rw [projection (b := Branch.bit strict) (v := strict) rfl]
  rfl

theorem absent_arguments (cfg : Input) (cx : Ctx) :
    Asked cfg F.state_initial_0 cx globalEnv (units arguments) false := by
  have scope := Script.Global.initial_scope
  have actual := Script.Global.identifier_exists cfg cx scope.state scope.chain
    scope.dispatch spelling
  refine ⟨⟨_,_,?_,Script.Global.notFound_result scope.state,actual⟩,
    fun run code => Script.Global.identifier_missing scope.state scope.chain scope.dispatch run code⟩
  change op {} _ [globalLoc.val,F.lit19.val] = _
  rw [Script.Global.location,spelling]
  exact node_eq r706 (both_ok globalEnv_clean (text_clean _))

theorem strictRoot : FreshEval F.state_initial_0 (entry true) 1 :=
  ⟨initial_typed_state,entry_context true,Script.Series.at_start⟩

def evalStart : Bool → St
  | true => strictRoot.store
  | false => F.state_initial_0

def evalCaller : Bool → Ctx
  | true => inEval (entry true) 1
  | false => entry false

def evalAddress : Bool → Nat
  | true => 2
  | false => 1

theorem eval_state (strict : Bool) : StateOK (evalStart strict).val := by
  cases strict
  · exact initial_typed_state
  · exact strictRoot.layout.state

theorem eval_context_ok (strict : Bool) :
    Context (evalStart strict).val (evalCaller strict).val := by
  cases strict
  · exact entry_context false
  · exact strictRoot.layout.context

theorem eval_alloc (strict : Bool) :
    Allocation (evalStart strict).val (evalAddress strict) := by
  cases strict
  · exact Script.Series.at_start
  · exact Script.Series.at_start.env_step _

theorem ready_declarations (ready : Ready file strict items) (itemsOk : Entries items) :
    EvalDeclarations (prepare file).val [] strict := by
  have fields := ready.plain itemsOk
  refine ⟨fields.clean,?_,fields.functions,fields.variables⟩
  rw [ready.annotated,Script.Series.mode_raw itemsOk]

theorem no_variables (cfg : Input) (declared : EvalDeclarations p [] strict) :
    ∃ lex l, Entry cfg F.state_initial_0 (entry strict) strict p strict lex
      (evalStart strict) (evalCaller strict) l [] false (evalStart strict) := by
  cases strict
  · have live := Script.Series.at_start.global
    refine ⟨_,globalEnv,Entry.reuse (root_mode false) (entry_context false)
      ⟨declared,?_,absent_arguments _ _,Hoisted.nil initial_typed_state live⟩⟩
    exact ⟨globalLoc,F.nil_0,Script.Global.variable_head (Script.Global.entry_root false),
      Script.Global.location,by rw [nil_eq]; exact Catch.nil_ok⟩
  · refine ⟨Catch.pushed (entry true) 1,index 1,root_mode true,strictRoot.layout,
      declared,?_,strictRoot.probe,Hoisted.nil strictRoot.layout.state strictRoot.record.live⟩
    refine ⟨Catch.address 1,F.execution_ctx_lexical_env_1 (entry true),strictRoot.head,rfl,?_⟩
    change (op {} _ [(entry true).val]).ok = true
    rw [strictRoot.scope.lex]
    exact (lexical strictRoot.context).clean strictRoot.state

end JsProof.JSCert.Typed.Invariant.Local
