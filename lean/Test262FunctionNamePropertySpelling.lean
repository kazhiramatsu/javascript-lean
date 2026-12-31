import Test262FunctionNamePropertyProjection

/-! Each own data property is the identity created by that expression.
No implementation choice about a pattern spelling affects key separation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameProperty
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

def data (k : Name) : Descriptor := .fresh (.object k.id)
def target (r : Render) := install r data labels {}
def heap (r : Render) (f : Form) := store (target r) (titleSlot r f.metadata .data)

theorem listed (k : Name) : k ∈ labels := by
  cases k <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail

def Post (r : Render) (f : Form) (k : Name) :=
  let h := heap r f
  Created f (k.display r) ∧
  (k.label r).resolve symbols = some (k.resolved r) ∧
  Get FunctionSurface.call h 0 (k.keyAt r) (.object 0) 1 (.normal (.object k.id),h) ∧
  Get FunctionSurface.call h k.id (key "name") (.object k.id) 1
    (.normal (.primitive (.text (title f (k.display r)))),h)

theorem post (r : Render) (f : Form) (k : Name) : Post r f k := by
  refine ⟨created ..,resolves ..,?_,?_⟩
  · exact ⟨_,.own (o:=target r) rfl (installed _ data {} (listed k)),.data⟩
  · rw [← FunctionNameFor.inferred]
    exact title_get ..

theorem alternate_bad :
    title (⟨.regular,none⟩ : Form) (Name.pattern.display RegExpReplacementRendering.grouped) ≠
      FunctionMetadata.ascii "/a/" := by decide

end JsProof.Test262.FunctionNameProperty
