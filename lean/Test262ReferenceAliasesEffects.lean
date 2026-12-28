import Test262ReferenceAliasesArray

/-!
All element strings are arbitrary UTF-16 lists. The original alias observes a push even before the repeated var initializer. A later write through the second pair preserves the first array's complete descriptor list. Reassigning only items preserves the old identity in itemsRef.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceAliases
open Values (Text)
open GeneratorMeta (V key ascii str num flag unpack repack)
open Objects (Object ObjectId Descriptor Key Outcome)
open Objects.Assign (lengthKey indexKey)
open ObjectBox (World State Brand put)

def text (s : Text) : V := .primitive (.text s)

structure Triple where
  a : Text
  b : Text
  c : Text
  deriving Lean.ToExpr, DecidableEq

def Triple.values (x : Triple) : List V := [text x.a,text x.b,text x.c]

def array (n : Nat) (xs : List V) := Objects.Arrays.build (some arrayProto) n (xs.map some)

def pair (h : World) (x : Triple) : World :=
  let stored := allocate h (array 3 x.values)
  put (put stored "items" (.object h.nodes.length)) "itemsRef" (.object h.nodes.length)

def prepare (h : World) (x : Triple) : Option World := do
  alias (← assignArray h x.values)

def firstId := realm.nodes.length
def secondId := firstId + 1

def field (h : World) (name : String) (k : Key) : Option V := do
  let .object i ← ObjectBox.lookup h name | none
  ObjectBox.read h i k

def first (x : Triple) := pair realm x

def grown (x : Triple) (v : Text) :=
  (first x).setNode firstId (array 4 (x.values ++ [text v]))

def kept (x : Triple) (v : Text) := put (grown x v) "itemsRef" (.object firstId)

def second (x : Triple) (v : Text) (y : Triple) := pair (kept x v) y

def revised (x : Triple) (v : Text) (y : Triple) (z : Text) :=
  (second x v y).setNode secondId (array 3 {y with b := z}.values)

def modify (h : World) (z : Text) : Option World := do
  let .object i ← ObjectBox.lookup h "items" | none
  let (.normal (),t) ← store h i (indexKey 1) (text z) | none
  pure t

def replaced (x : Triple) (a b : Text) :=
  put (allocate (first x) (array 2 [text a,text b])) "items" (.object secondId)

theorem prepared (x : Triple) :
    prepare realm x = some (first x) ∧
    ObjectBox.lookup (first x) "items" = some (.object firstId) ∧
    ObjectBox.lookup (first x) "itemsRef" = some (.object firstId) := ⟨rfl,rfl,rfl⟩

def plan (v : Text) : Objects.ArrayUpdate.Plan :=
  .ends (Objects.ArrayEnds.insert firstId 3 3 [text v])

theorem push_plan (x : Triple) (v : Text) :
    Objects.ArrayUpdate.prepare ops (first x) (request firstId (text v)) =
      some (.normal (plan v),first x) := rfl

theorem push_actions (x : Triple) (v : Text) :
    Objects.ArrayEdit.Steps ops (first x) (plan v).script
      ⟨.normal (),grown x v,[.put firstId 3 (text v),.resize firstId 4]⟩ := by
  have indexed : store (first x) firstId (indexKey 3) (text v) = some (.normal (),grown x v) := rfl
  have length : store (grown x v) firstId lengthKey (num 4) = some (.normal (),grown x v) := rfl
  exact Objects.ArrayEdit.Steps.more (ops := ops) (h := first x) (t := grown x v) (a := .put firstId 3 (text v)) indexed
    (Objects.ArrayEdit.Steps.more (ops := ops) (h := grown x v) (t := grown x v) (a := .resize firstId 4) length .done)

theorem two_writes (x : Triple) (v : Text) :
    Objects.ArrayUpdate.Executes ops (first x) (request firstId (text v))
      (.normal (num 4),grown x v) 2 :=
  .ready (push_plan x v) (push_actions x v)

theorem perform (x : Triple) (v : Text) : push (first x) (text v) = some (num 4,grown x v) := by
  have done := Objects.ArrayUpdate.invoke_iff.mpr ⟨2,two_writes x v,Nat.le_refl 2⟩
  unfold push
  refine repack (prepared x).2.1 ?_
  have found : guard (ObjectBox.read (first x) firstId (key "push") = some (.object methodId)) =
      some () := rfl
  exact repack found (repack done rfl)

theorem appended (x : Triple) (v : Text) :
    push (first x) (text v) = some (num 4,grown x v) ∧
    alias (grown x v) = some (kept x v) ∧
    field (grown x v) "itemsRef" (indexKey 3) = some (text v) ∧
    field (kept x v) "itemsRef" lengthKey = some (num 4) :=
  ⟨perform x v,rfl,rfl,rfl⟩

theorem updated (x : Triple) (v : Text) (y : Triple) (z : Text) :
    prepare (kept x v) y = some (second x v y) ∧
    modify (second x v y) z = some (revised x v y z) ∧
    field (revised x v y z) "itemsRef" (indexKey 1) = some (text z) ∧
    field (revised x v y z) "items" lengthKey = some (num 3) ∧
    (revised x v y z).node firstId = (grown x v).node firstId :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem reassigned (x : Triple) (a b : Text) :
    Assigned (first x) [text a,text b] (replaced x a b) ∧
    ObjectBox.lookup (replaced x a b) "items" = some (.object secondId) ∧
    ObjectBox.lookup (replaced x a b) "itemsRef" = some (.object firstId) ∧
    field (replaced x a b) "itemsRef" (indexKey 1) = some (text x.b) ∧
    field (replaced x a b) "items" (indexKey 1) = some (text b) ∧
    ObjectBox.loose (replaced x a b) (.object secondId) (.object firstId) = some false :=
  ⟨assigned_iff.mp rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ReferenceAliases
