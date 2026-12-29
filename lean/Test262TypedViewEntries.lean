import Test262TypedDefineResizeKey
import ObjectCollectDescriptors

/-! Distinguish direct definitions from the single-entry descriptor
bag. The latter performs an ordinary assignment and a full collection
pass before applying its only descriptor to the integer-indexed target. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.TypedViewEntries
open Values Objects
open TypedArrays (Element)
open Objects.Properties (Hooks Collects toDescriptor)
open TypedViewDefine (literal data)

def plain : Objects.Object := {prototype := some 0}

def bag (e : Element) (v : Nat) (o : Objects.Object) : Heap Unit :=
  ⟨[{},literal e v,o],()⟩

def entry (k : Key) := plain.put k (.fresh (.object 1))

theorem installed (e : Element) (v : Nat) (k : Key) (call : Calls Unit) :
    Objects.Set call (bag e v plain) 2 k (.object 1) (.object 2) 2
      (.normal true,bag e v (entry k)) :=
  set_iff.mpr rfl

theorem own_one (k : Key) :
    (entry k).ownKeys = [k] ∧ (entry k).own k = some (.fresh (.object 1)) :=
  ⟨rfl,plain.own_put _ _⟩

theorem collected (e : Element) (v : Nat) (k : Key) (hooks : Hooks Unit) :
    Collects hooks 2 2 (bag e v (entry k)) (entry k).ownKeys
      (.normal [(k,data e v)],bag e v (entry k)) := by
  apply Objects.Properties.collect_iff.mp
  have picked : Objects.Properties.extract hooks 2 (bag e v (entry k)) 2 k =
      some (.normal (some (data e v)),bag e v (entry k)) := by
    unfold Objects.Properties.extract
    rw [show (bag e v (entry k)).node 2 = some (entry k) from rfl]
    dsimp only
    rw [(own_one k).2]
    rfl
  rw [(own_one k).1,Objects.Properties.collect,picked]
  rfl

inductive Input (e : Element) (i v : Nat) : Bool → Prop where
  | direct :
      (∀ hooks, toDescriptor hooks (TypedViewDefine.realm e v) 2 (.object 1) =
        some (.normal (data e v),TypedViewDefine.realm e v)) →
      Input e i v false
  | many :
      (∀ call, Objects.Set call (bag e v plain) 2 (Assign.indexKey i) (.object 1) (.object 2) 2
        (.normal true,bag e v (entry (Assign.indexKey i)))) →
      (∀ hooks, Collects hooks 2 2 (bag e v (entry (Assign.indexKey i)))
        (entry (Assign.indexKey i)).ownKeys
        (.normal [(Assign.indexKey i,data e v)],bag e v (entry (Assign.indexKey i)))) →
      Input e i v true

theorem input (e : Element) (i v : Nat) (many : Bool) : Input e i v many := by
  cases many with
  | false => exact .direct (TypedViewDefine.converted_literal _ _)
  | true => exact .many (installed _ _ _) (collected _ _ _)

end JsProof.Test262.TypedViewEntries
