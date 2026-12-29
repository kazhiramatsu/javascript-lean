import Test262ErrorIdentitySpoof

/-!
The observable result is a brand test, not a lookup. Each step reads the current heap, builds its argument and hands the resulting heap to the following assertion. The argument fragment retains the difference between no arguments and undefined and between literal and called small bigints. No other object capability influences the slot test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData)
open ErrorFamily (Family)

inductive Ordinary where
  | object | array | function | regexp
  deriving Repr, Lean.ToExpr

def Ordinary.image (r : Target) : Ordinary → Object
  | .object => { prototype := some r.objectRoot }
  | .array => emptyList r
  | .function => { prototype := some r.functionRoot }
  | .regexp => { prototype := some (if r = .other then 61 else 60) }

inductive Subject where
  | missing
  | primitive (d : Datum)
  | bigInt (n : Nat) (called : Bool)
  | symbol
  | plain (origin : Target) (image : Ordinary)
  | constructor (origin : Target) (k : Kind)
  | instanceOf (origin : Target) (k : Kind)
  deriving Repr, Lean.ToExpr

def Subject.expected : Subject → Bool
  | .instanceOf .. => true
  | _ => false

def Subject.evaluate (h : Store) : Subject → V × Store
  | .missing => (.undef,h)
  | .primitive d => (.primitive d,h)
  | .bigInt n _ => (.primitive (.big (Int.ofNat n)),h)
  | .symbol => (.symbol 2,h)
  | .plain r image =>
    let (i,t) := place h false (image.image r)
    (.object i,t)
  | .constructor r k => (.object (r.ctor k),h)
  | .instanceOf r k => create h r k

theorem Subject.exact {h : Store} (ok : Ready h) (x : Subject) :
    Ready (x.evaluate h).2 ∧ isError (x.evaluate h).2 (x.evaluate h).1 = x.expected := by
  cases x with
  | missing | primitive | bigInt | symbol => exact ⟨ok,rfl⟩
  | plain r tag =>
    let o := tag.image r
    exact ⟨ok.placed false o,ok.live.fresh false o⟩
  | constructor r k => exact ⟨ok,(not_constructor h r k ok).1⟩
  | instanceOf r k => exact ok.create r k

structure Check where
  subject : Subject
  expected : Bool
  deriving Repr, Lean.ToExpr

def agrees (q : Check) : Bool := decide (q.subject.expected = q.expected)

def Check.step (q : Check) (h : Store) :=
  let (v,t) := q.subject.evaluate h
  (isError t v,t)

inductive Sequence : Store → List Check → Store → Prop where
  | nil : Sequence h [] h
  | cons : c.step h = (c.expected,t) → Sequence t cs u → Sequence h (c::cs) u

theorem Sequence.final {h : Store} (ok : Ready h) (xs : Sequence h cs t) : Ready t := by
  induction xs with
  | nil => exact ok
  | @cons t cs u h c same _ ih =>
    have eq := congrArg Prod.snd same
    change (c.subject.evaluate h).2 = t at eq
    exact ih (eq ▸ (c.subject.exact ok).1)

theorem agrees_iff {h : Store} (ok : Ready h) :
    ∀ cs : List Check, cs.all agrees = true ↔ ∃ t, Sequence h cs t := by
  intro cs
  induction cs generalizing h with
  | nil => exact ⟨fun _ => ⟨_,.nil⟩,fun _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨next,result⟩ := c.subject.exact ok
    rw [List.all_cons,Bool.and_eq_true,agrees,decide_eq_true_eq]
    constructor
    · intro ⟨eq,passed⟩
      obtain ⟨t,seq⟩ := (ih next).mp passed
      exact ⟨_,.cons (Prod.ext (result.trans eq) rfl) seq⟩
    · intro ⟨t,seq⟩
      cases seq with
      | cons same tail =>
        have fst : isError (c.subject.evaluate h).2 (c.subject.evaluate h).1 = c.expected :=
          congrArg Prod.fst same
        have snd := congrArg Prod.snd same
        change (c.subject.evaluate h).2 = _ at snd
        exact ⟨result.symm.trans fst,(ih next).mpr ⟨t,snd.symm ▸ tail⟩⟩

def staticFn := GeneratorMeta.fn 1 "isError" 1 []
def methodRole : GeneratorMeta.Role := .builtIn
def construct (h : Store) (callee : GeneratorMeta.Role) : Option (Outcome (List ObjectId) V) :=
  if callee.constructible then none else some (.typeError,h)

def Named (s : Text) :=
  staticFn.own (varKey "name") = some (.data (text s) false false true)

theorem named_iff : Named s ↔ s = ascii "isError" := by
  have yes : Named (ascii "isError") := rfl
  constructor
  · intro seen
    have eq := seen.symm.trans yes
    cases eq
    rfl
  · rintro rfl
    exact yes

def NotConstructor (expected : Bool) :=
  methodRole.callable = true ∧ methodRole.constructible = expected ∧
    construct seed methodRole = some (.typeError,seed)

theorem ctor_iff : NotConstructor b ↔ b = false :=
  ⟨fun p => p.2.1.symm,fun e => ⟨rfl,e.symm,rfl⟩⟩

end JsProof.Test262.ErrorIdentity
