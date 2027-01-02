import FlowFunctionResolutionScope
import FlowFunctionResolutionRepeated
import FlowFunctionResolutionOverride
import FlowFunctionResolutionExpression
import FlowFunctionResolutionBinding
import FlowFunctionResolutionDormant

/-!
Plan selection follows the parsed syntax. Each case returns its actual
VM state, including the local declaration record for deletion, the
registry of dormant bodies, the closure heap or the global object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionResolutionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (World State Frame Env enter bodyAt)
open FunctionNew (Form base)
open FunctionResolution (Mode string)
open VariableGlobal (Reference value global)
open VariableHoist (populate)
variable {A B S : Type} {g t : Object} {h u : World} {i j : ObjectId} {x y : V}
  {strict : Bool} {p : FunctionResolution.Program}

abbrev Script := FunctionResolution.Program

def run (strict : Bool) : Script → CasePlan (List V)
  | .localNull _ => ⟨Object,global "x",nullResult strict⟩
  | .implicit .. => ⟨Object,global "__x",uncaptured strict false⟩
  | .confined => ⟨Object,global "__x",uncaptured strict true⟩
  | .throwText s _ => ⟨Object,global "x",catchValue strict (string s)⟩
  | .signal => ⟨Object,global "x",catchValue strict (flag true)⟩
  | .fallthrough _ => ⟨Object,global "x",complete strict false⟩
  | .bare .. => ⟨Object,global "x",complete strict true⟩
  | .privateExpr n .. => ⟨World,FunctionResolution.Expression.initial,privateResult strict n⟩
  | .method s .. => ⟨World,base {},method strict (string s)⟩
  | .deletion inside s =>
    ⟨FunctionResolution.Binding.Record,FunctionResolution.Binding.initial inside,
      deletion strict inside (string s)⟩
  | .expressions named a b .. =>
    ⟨World,FunctionResolution.Expression.initial,expressions strict named (string a) (string b)⟩
  | .overwrite inside n .. =>
    ⟨World,base {},if inside then localRun strict (num n) else globalRun strict (num n)⟩
  | .duplicate n s => ⟨World,base {},compare strict (num n) (string s)⟩
  | .last a b .. => ⟨World,base {},both strict (string a) (string b)⟩
  | .dormant s => ⟨Registry,base {},allDormant s⟩
  | .nested .. => ⟨Registry,base {},hiddenNested⟩
  | .escaped before s _ =>
    ⟨World,base {},old strict (FunctionResolution.sequence before ++ [("__func",string s)])⟩

theorem run_eq (strict p) : (run strict p).view = FunctionResolution.execute strict p := by
  cases p with
  | localNull => exact null_eq strict
  | implicit => exact uncaptured_eq strict false
  | confined => exact uncaptured_eq strict true
  | throwText => exact catch_eq ..
  | signal => exact catch_eq ..
  | fallthrough => exact complete_eq strict false
  | bare => exact complete_eq strict true
  | privateExpr => exact private_eq ..
  | method => exact method_eq ..
  | deletion => exact deletion_eq ..
  | expressions => exact expressions_eq ..
  | overwrite inside n _ _ =>
    cases inside
    · exact globalRun_eq strict (num n)
    · exact localRun_eq strict (num n)
  | duplicate => exact compare_eq ..
  | last => exact both_eq ..
  | dormant => exact dormant_eq ..
  | nested => exact hiddenNested_eq
  | escaped => exact old_eq ..

theorem run_iff {xs} :
    (∃ t, (run strict p).Trace xs t) ↔ FunctionResolution.execute strict p = some xs := by
  rw [view_iff,run_eq]

theorem continuation {k : List V → Code (run strict p).Storage A}
    {a : A} {t : (run strict p).Storage} (mode : p.mode.includes strict = true) :
    Trace ((run strict p).program.bind k) (run strict p).initial a t ↔
      ∃ u, (run strict p).Trace p.actual u ∧ Trace (k p.actual) u a t :=
  follows (p := run strict p) ((run_eq strict p).trans (FunctionResolution.runs strict p mode))

end JsProof.Test262.FunctionResolutionComposition
