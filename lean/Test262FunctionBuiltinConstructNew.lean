import Test262FunctionBuiltinConstructCatalog

/-! The callback parameter is an alias of the value already read. Evaluate
new method() with no argument effects or invocation of its target. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinConstruct
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open FunctionBuiltinPrototype (Tag constructors Visits visits globals functionPrototype)

def attempt (p : Constructors.Path) : Constructors.Attempt :=
  ⟨some ⟨false,"method",.alias p⟩,.function,⟨"method",[]⟩,[],none⟩

def Raises (n : Bool) (p : Constructors.Path) (m : Method) :=
  Known n p m ∧ ¬ Constructors.Constructible (.method m) ∧
    ∀ now start, Constructors.EvaluateNew (catalog n p.root) now (attempt p)
      start .typeError start

theorem raises {n p m} (bound : Known n p m) : Raises n p m := by
  refine ⟨bound,Constructors.method_not_constructor _,fun _ _ => ?_⟩
  exact .rejects (.alias .alias) bound .done (Constructors.method_not_constructor m)

def origin (m : Method) : Constructors.Path := ⟨"globalThis",[m.key]⟩

theorem globals_bound {n m} (hit : m ∈ globals) : Known n (origin m) m := by
  unfold globals FunctionBuiltinPrototype.functions at hit
  simp only [List.map_cons,List.map_nil] at hit
  cases hit <;> try rfl
  repeat first | rfl | (rename_i h; cases h <;> try rfl)

theorem globals_rejected (n : Bool) : Visits globals (fun m =>
    FunctionBuiltinPrototype.Intrinsic m ∧ Raises n (origin m) m) :=
  visits (by decide) fun m hit => ⟨FunctionBuiltinPrototype.listed _ hit,
    raises (globals_bound hit)⟩

end JsProof.Test262.FunctionBuiltinConstruct
