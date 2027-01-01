import Test262ObjectLiteral

/-! The legacy relational endpoint allows an ordinary write that
    creates a property. Its separate executable checker requires an
    existing own descriptor. Preserve both contracts and exhibit a
    parsed program at their boundary. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
namespace JsProof.Test262.ObjectLiteral.LiteralBoundary
open Values Objects

def source := "var x={};x.a=true;"
def statements : List Statement :=
  [.declare "x" (some (.literal [])),.write "x" (unitCodes "a") (.flag true)]
def program := Program.statements statements
def tokens : Tokens :=
  match lexAll source with
  | .ok ts => ts
  | .error _ => []

theorem parsed : lexAll source = .ok tokens ∧ parse tokens = some program := ⟨rfl,rfl⟩

def start := initial statements
def bound : Store :=
  let h := (fresh start).2
  h.setNode global ((reserved statements).put (key "x") (.data (.object 4) true true false))

def final : Store :=
  bound.setNode 4 (ordinary.put (key "a") (.fresh (.primitive (.flag true))))

theorem declaration (helper) :
    Step helper start (.declare "x" (some (.literal []))) (bound,none) :=
  step_sound rfl

theorem addition (helper) :
    Step helper bound (.write "x" (unitCodes "a") (.flag true)) (final,none) :=
  Step.write ⟨4,rfl,Objects.set_iff.mpr rfl⟩

theorem accepted (helper : Bool) : program.Success helper :=
  ⟨⟨final,[]⟩,Executed.statements (.cons (declaration helper) (.cons (addition helper) .nil))⟩

theorem rejected (helper : Bool) : program.check helper = false := rfl

theorem separates (helper strict : Bool) :
    Pass helper strict (script strict source) ∧
    parse tokens = some program ∧ program.Success helper ∧ program.check helper = false :=
  ⟨⟨tokens,program,lexedWith lexAll (header := "") (body := source) rfl rfl parsed.1 strict,
    parsed.2,accepted helper⟩,parsed.2,accepted helper,rejected helper⟩

end JsProof.Test262.ObjectLiteral.LiteralBoundary
