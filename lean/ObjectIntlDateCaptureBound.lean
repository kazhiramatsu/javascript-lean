import ObjectIntlDateAccess

/-!
ECMA-402 §11.3.3. The Format function ignores the call-site this value.
Read the captured formatter from the cache and pass the original Date to
the conversion machine before consulting the locale-data function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateCapture
open Values (Text)
open Bound (State create getter Fallback brand)
open Dates (Epoch)
open DatePrimitive (ops heap)

abbrev Renderer := ObjectId → Int → Text

def invoke (render : Renderer) (h : State) (f : ObjectId) (_receiver : Value)
    (ms : Int) (codec : Strings.Codec) (proto : ObjectId) : Option Text := do
  let some (.date,owner) := h.extra.captures f | none
  let (.normal (instant,none),_) ← DateClip.single (brand h) owner (ops ms codec)
    proto heap (.object 0) | none
  return render owner instant

def Callable (h : State) (f owner : ObjectId) := ∀ (render : Renderer) (ms : Int),
  (Epoch.finite ms).Valid → ∀ codec proto self,
    invoke render h f self ms codec proto = some (render owner ms)

theorem callable {h : State} {f owner} (capture : h.extra.captures f = some (.date,owner))
    (valid : brand h owner Service.dateTime.name = true) : Callable h f owner := by
  intro render ms ok codec proto self
  rw [invoke,capture]
  have step := DatePrimitive.single valid ok codec proto
  dsimp only
  rw [step]
  rfl

def Shared (proto fn : ObjectId) (h : State) : Prop :=
  let (owner,t) := create .date proto h
  h.node owner = none ∧
  ∀ mode fallback, ∃ f u,
    getter .date fn mode fallback (.object owner) t = (.normal (.object f),u) ∧
    t.node f = none ∧ u.extra.captures f = some (.date,owner) ∧
    (∀ b g, getter .date fn b g (.object owner) u = (.normal (.object f),u)) ∧
    Callable u f owner ∧
    ∀ render ms, (Epoch.finite ms).Valid → ∀ codec p,
      ∃ value, invoke render u f (.object owner) ms codec p = some value ∧
        invoke render u f .undef ms codec p = some value

theorem shared (proto fn : ObjectId) (h : State) : Shared proto fn h := by
  obtain ⟨fresh,_,first⟩ := DateAccess.received proto fn h
  refine ⟨fresh,?_⟩
  intro mode fallback
  obtain ⟨f,u,hit,new,held,valid,repeated⟩ := first mode fallback
  have call := callable held valid
  exact ⟨f,u,hit,new,held,repeated,call,fun r n ok codec p =>
    ⟨_,call r n ok codec p _,call r n ok codec p _⟩⟩

end JsProof.Objects.Intl.DateCapture
