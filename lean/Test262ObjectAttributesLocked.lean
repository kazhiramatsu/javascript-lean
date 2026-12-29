import Test262AccessorCatalogueRealm
import Test262ReferenceCounterUpdate
import ObjectDelete

/-!
A rejected [[Set]] to a nonwritable own slot and an unsuccessful deletion of a nonconfigurable slot preserve the heap. Strict mode converts each failure to a TypeError. Sloppy assignment continues and deletion returns false.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ObjectAttributes
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open ReferenceDelete (context start put read own ordinary constant)
open ReferenceFields (World get write hooks CheckedGet CheckedSet)
open AnnexProperty (allowed permit)
open AccessorCatalogue (Family realm numeric)

def prepare (names : List String) : World :=
  realm.setNode 0 (VariableHoist.populate false AccessorCatalogue.global (names.map key))

def attempt (strict : Bool) (h : World) (i : ObjectId) (k : Key) (v : V) :=
  (Objects.set hooks h i k v (.object i) h.nodes.length).map
    (Objects.Compound.setResult strict)

def remove (strict : Bool) (h : World) (i : ObjectId) (k : Key) :=
  (Objects.Deletion.remove h i k).map (Objects.Deletion.enforce strict)

theorem locked {h : World} {o i k old e}
    (node : h.node i = some o) (found : o.own k = some (.data old false e false)) (v : V) :
    attempt false h i k v = some (.normal (),h) ∧
    attempt true h i k v = some (.typeError,h) ∧
    remove false h i k = some (.normal false,h) ∧
    remove true h i k = some (.typeError,h) ∧ CheckedGet h i k old h := by
  have length := Objects.Heap.node_lt node
  have search : Objects.Search h i k h.nodes.length
      (some ⟨i,.data old false e false⟩) :=
    Objects.Search.mono (Objects.Search.own (n := 0) node found)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) length)
  have rejected : Objects.Set hooks h i k v (.object i) h.nodes.length (.normal false,h) :=
    ⟨_,search,.readonly⟩
  obtain ⟨loose,strict⟩ := Objects.Deletion.locked_status node found rfl
  rw [attempt,attempt,Objects.set_iff.mp rejected]
  exact ⟨rfl,rfl,loose,strict,_,search,.data⟩

def math := Family.math.global
def number := Family.number.global

theorem math_locked (v : V) (g : Object) :
    let h := realm.setNode 0 g
    attempt false h math (key "E") v = some (.normal (),h) ∧
    attempt true h math (key "E") v = some (.typeError,h) ∧
    CheckedGet h math (key "E") (numeric Constants.Positive.e.value) h := by
  have all := locked (h := realm.setNode 0 g) (i := math) (k := key "E")
    (old := numeric Constants.Positive.e.value) (e := false) (o := AccessorCatalogue.math)
    rfl rfl v
  exact ⟨all.1,all.2.1,all.2.2.2.2⟩

theorem nan_locked :
    remove false realm number (key "NaN") = some (.normal false,realm) ∧
    remove true realm number (key "NaN") = some (.typeError,realm) ∧
    CheckedGet realm number (key "NaN") (numeric .nan) realm := by
  have all := locked (h := realm) (i := number) (k := key "NaN")
    (old := numeric .nan) (e := false) (o := AccessorCatalogue.constructor .number) rfl rfl .undef
  exact all.2.2

def remember : Objects.Assignment.Env.Right Unit := fun h _ => do
  let (.object i,h) ← read "Math" false h | none
  let (v,h) ← get h i (key "E")
  pure (.normal v,h)

def saved (strict : Bool) (rhs : Nat) : Option World := do
  let t ← put "__e" remember (prepare ["__e"]) strict
  let (.object i,t) ← read "Math" strict t | none
  let (.normal (),t) ← attempt strict t i (key "E") (num rhs) | none
  let (.object i,t) ← read "Math" strict t | none
  let (.primitive (.number a),t) ← get t i (key "E") | none
  let (.primitive (.number b),t) ← read "__e" strict t | none
  guard (a.strictEqual b)
  pure t

def preserved := realm.setNode 0
  (AccessorCatalogue.global.put (key "__e") (ReferenceDelete.cell (numeric Constants.Positive.e.value)))

theorem saved_both (rhs : Nat) : saved false rhs = some preserved ∧ saved true rhs = none :=
  ⟨rfl,rfl⟩

def deleted (strict : Bool) (expected : Bool) (excluded : Text) : Option World := do
  let (.object i,t) ← read "Number" strict realm | none
  let (.normal b,t) ← remove strict t i (key "NaN") | none
  guard (b = expected)
  let (.object i,t) ← read "Number" strict t | none
  let (v,t) ← get t i (key "NaN")
  guard (IntrinsicType.typeOf AccessorCatalogue.callable v ≠ .primitive (.text excluded))
  pure t

theorem deleted_iff {strict b s t} : deleted strict b s = some t ↔
    strict = false ∧ b = false ∧ s ≠ ascii "number" ∧ t = realm := by
  have normalized : deleted false b s = (do
      guard (false = b)
      guard (str "number" ≠ Objects.Value.primitive (.text s))
      pure realm) := rfl
  cases strict with
  | true =>
    constructor
    · intro ok; cases ok
    · rintro ⟨bad,_⟩; cases bad
  | false =>
    rw [normalized]
    constructor
    · intro ok
      obtain ⟨_,first,ok⟩ := unpack ok
      obtain ⟨_,second,ok⟩ := unpack ok
      cases ok
      exact ⟨rfl,(allowed first).symm,fun same => allowed second (by rw [same]; rfl),rfl⟩
    · rintro ⟨_,rfl,ne,rfl⟩
      refine repack (permit rfl) (repack (permit ?_) rfl)
      intro eq
      exact ne (Values.Datum.text.inj (Objects.Value.primitive.inj eq.symm))

end JsProof.Test262.ObjectAttributes
