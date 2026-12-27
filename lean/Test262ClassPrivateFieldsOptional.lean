import Test262ClassPrivateFieldsReady

/-!
OptionalExpression short-circuits before ChainEvaluation. In the
nested chain o?.c.#f, only o is a short-circuit point. A missing c
therefore supplies undefined as the base of an ordinary private read
and produces a TypeError instead of a normal undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateFields
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (Assertion Observed observe Verified)
open CompoundPrivate (applyCode)

def address (a : Address) (i : ObjectId) := {a with receiver := i}

def follow (h : World) (a : Address) (v : V) : Option Classes.Computed := do
  let obj ← Lineage.coerce ClassPrivateBase.realm h v
  obj.bind fun i t => Classes.privateRead applyCode t (address a i)

def access (h : World) (a : Address) (nested : Bool) : V → Option Classes.Computed
  | .primitive .undef | .primitive .null => some (.normal .undef,h)
  | .object i => do
    if nested then
      let v ← observe h i (key "c") .read
      follow h a v
    else follow h a (.object i)
  | _ => none

inductive Access (h : World) (a : Address) :
    Bool → V → Classes.Computed → Prop where
  | stopped {nested v} : Lineage.Nullish v → Access h a nested v (.normal .undef,h)
  | direct {i out} : Classes.privateRead applyCode h (address a i) = some out →
      Access h a false (.object i) out
  | nested {i v out} : Observed h i (key "c") .read v → follow h a v = some out →
      Access h a true (.object i) out

variable {h t : World} {a : Address} {v : V} {i : ObjectId} {d : Datum}
  {nested : Bool} {out : Classes.Computed}

theorem short (skip : Lineage.Nullish v) (h : World) (a : Address) (nested : Bool) :
    access h a nested v = some (.normal .undef,h) := by
  rcases skip with rfl | rfl <;> rfl

theorem subsequent (skip : Lineage.Nullish v) (h : World) (a : Address) :
    follow h a v = some (.typeError,h) := by
  rcases skip with rfl | rfl <;> rfl

theorem follow_object :
    follow h a (.object i) = Classes.privateRead applyCode h (address a i) := rfl

theorem access_iff : access h a nested v = some out ↔ Access h a nested v out := by
  constructor
  · intro ok
    cases v with
    | primitive d =>
      cases d <;> cases ok
      · exact .stopped (.inl rfl)
      · exact .stopped (.inr rfl)
    | symbol => cases ok
    | object i =>
      cases nested with
      | false => exact .direct ok
      | true =>
        obtain ⟨_,read,next⟩ := unpack ok
        exact .nested (ClassPrivateMembers.observe_iff.mp read) next
  · intro rel
    cases rel with
    | stopped skip => exact short skip _ _ _
    | direct read => exact read
    | nested read next => exact repack (ClassPrivateMembers.observe_iff.mpr read) next

theorem ready (held : Classes.findSlot h a = some (.field d)) :
    access h a false (.object a.receiver) = some (.normal d,h) := by
  apply access_iff.mpr
  apply Access.direct
  change Classes.privateRead applyCode h a = _
  rw [Classes.privateRead,held]

theorem wrong (missing : Classes.findSlot h (address a i) = none) :
    access h a false (.object i) = some (.typeError,h) :=
  access_iff.mpr (.direct (Classes.wrong_brand applyCode h _ .undef missing).1)

theorem missing (read : Observed h i (key "c") .read v) (skip : Lineage.Nullish v)
    (a : Address) :
    access h a true (.object i) = some (.typeError,h) :=
  access_iff.mpr (.nested read (subsequent skip _ _))

theorem nested_get (ok : Access h a true (.object i) out) (call : Calls Memory) :
    ∃ v, Get call h i (key "c") (.object i) h.nodes.length (.normal v,h) ∧
      follow h a v = some out := by
  cases ok with
  | stopped skip => rcases skip with impossible | impossible <;> cases impossible
  | nested read next => exact ⟨_,read.get call,next⟩

theorem through (read : Observed h i (key "c") .read (.object a.receiver))
    (held : Classes.findSlot h a = some (.field d)) :
    access h a true (.object i) = some (.normal d,h) := by
  apply access_iff.mpr
  exact .nested read (ready held)
end JsProof.Test262.ClassPrivateFields
