import Test262DecoratorGroupsStore

/-!
Stage all private methods, initialize the constructor's private slots
and enter its static block. In this fragment only static methods can be
read through a PrivateIdentifier. Other classes and all unsupported
private field and accessor lookups are excluded by the reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Objects
open JsProof.Values (Datum Text)
open Classes (Store)

def address (receiver owner : ObjectId) (n : Label) : Classes.Address :=
  ⟨receiver,owner,"#" ++ n.spell⟩

def capturePrivate : World → List Label → List (Label × ObjectId) × World
  | w,[] => ([],w)
  | w,n::ns =>
    let (id,t) := w.create (functionObject (35::n.units) 0) .empty
    let (rest,u) := capturePrivate t ns
    ((n,id)::rest,u)

def installPrivate (owner : ObjectId) : Store → List (Label × ObjectId) → Option Store
  | h,[] => some h
  | h,(n,id)::xs => do
    let (.normal (),t) := Classes.install h (address owner owner n) (.method id) | none
    installPrivate owner t xs

def preparePrivate (k : Class) (w : World) (names : List Label) : Option World := do
  let (defs,t) := capturePrivate w names
  let u ← installPrivate k.ctor t.heap defs
  some {t with heap := u, owner := some k.ctor}

/-- PrivateGet with function references. No prototype or public name
    search occurs. A missing brand throws, represented explicitly. -/
def privateGet (h : Store) (receiver owner : ObjectId) (n : Label) : Objects.Completion ObjectId :=
  match Classes.findSlot h (address receiver owner n) with
  | some (.method id) => .normal id
  | _ => .typeError

theorem privateGet_iff {h : Store} {r o n id} :
    privateGet h r o n = .normal id ↔
      Classes.findSlot h (address r o n) = some (.method id) := by
  unfold privateGet
  cases Classes.findSlot h (address r o n) with
  | none => constructor <;> intro e <;> cases e
  | some slot =>
    cases slot with
    | method => constructor <;> intro h <;> cases h <;> rfl
    | _ => constructor <;> intro e <;> cases e

theorem private_ready {h u : Store} {o n id}
    (ok : Classes.install h (address o o n) (.method id) = (.normal (),u)) :
    privateGet u o o n = .normal id := by
  unfold Classes.install at ok
  cases k : Classes.findSlot h (address o o n) with
  | none =>
    rw [k] at ok
    cases ok
    exact privateGet_iff.mpr (Classes.find_put ..)
  | some => rw [k] at ok; cases ok

theorem wrong_object (h : Store) (r o other : ObjectId) (n : Label) (id : ObjectId)
    (absent : Classes.findSlot h (address r o n) = none) (diff : r ≠ other) :
    privateGet (Classes.putSlot h (address other o n) (.method id)) r o n = .typeError := by
  unfold privateGet
  unfold address at absent ⊢
  rw [Classes.different_receiver h r other o _ diff,absent]

theorem wrong_owner (h : Store) (r o other : ObjectId) (n : Label) (id : ObjectId)
    (absent : Classes.findSlot h (address r o n) = none) (diff : o ≠ other) :
    privateGet (Classes.putSlot h (address r other n) (.method id)) r o n = .typeError := by
  unfold privateGet
  unfold address at absent ⊢
  rw [Classes.different_class h r o other _ diff,absent]

theorem prototype_irrelevant (h : Store) (nodes : List Object) (r o n) :
    privateGet {h with nodes := nodes} r o n = privateGet h r o n := rfl

end JsProof.Test262.DecoratorGroups
