import Test262IntlFallbackLink
import Test262SymbolRepresentation

/-!
The protocol uses two normalized symbol addresses. Relate them to
actual fresh allocations, including all admissible preceding pools.
Equal descriptions do not imply equal symbols. The registry is unused.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFallback
open Values Objects


open Symbols (Journal Token Pool Earlier replay)

def history : Journal := [.create (some description),.create (some description)]
def Realm.token : Realm → Token
  | .current => .allocated (.localId 0 (some description))
  | .foreign => .allocated (.localId 1 (some description))

theorem labels (r : Realm) :
    r.token.resolve (replay [] history) = some r.id ∧
    r.describe r.id = Symbols.description (replay [] history) r.id := by
  cases r <;> exact ⟨by kernel_rfl,by kernel_rfl⟩

structure Live (p : Pool) (r : Realm) (i : SymbolId) : Prop where
  resolved : r.token.resolve (replay p history) = some i
  unregistered : Symbols.keyFor (replay p history) i = none
  described : Symbols.description (replay p history) i = some description

theorem live {p : Pool} (earlier : Earlier p) (r : Realm) : ∃ i, Live p r i := by
  have model := Symbols.interprets earlier history
  obtain ⟨i,found,key,desc⟩ := model.realizes r.token (by cases r <;> kernel_rfl)
  refine ⟨i,found,?_,?_⟩
  · rw [key];cases r <;> rfl
  · rw [desc];cases r <;> rfl

structure Separate : Prop where
  empty : ∀ r : Realm, r.token.resolve (replay [] history) = some r.id ∧
    r.describe r.id = Symbols.description (replay [] history) r.id
  normalized : Realm.current.id ≠ Realm.foreign.id
  reserved : ∀ r : Realm, ∀ c : Symbols.Constant, r.id ≠ c.id
  fresh : ∀ p, Earlier p → ∃ i j, Live p .current i ∧ Live p .foreign j ∧ i ≠ j

theorem separate : Separate := by
  refine ⟨labels,distinct,private_key,?_⟩
  intro p earlier
  obtain ⟨i,left⟩ := live earlier .current
  obtain ⟨j,right⟩ := live earlier .foreign
  exact ⟨i,j,left,right,fun same => (show Realm.current.token ≠ Realm.foreign.token
    from by decide) ((Symbols.id_equivalence left.resolved right.resolved).mp same)⟩

end JsProof.Test262.IntlFallback
