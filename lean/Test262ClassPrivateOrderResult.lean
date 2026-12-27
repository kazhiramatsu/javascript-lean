import Test262ClassPrivateOrderRest

/-!
Classify the observed completion without projecting distinct failures
to a generic exception. A successful assignment is checked by an extra
PrivateGet of the same receiver and class-private name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)

def attempt (h : World) : Subject → Option Address → Option (Outcome Memory V)
  | .early,none => extracted .early none h
  | .poison,some a => extracted .poison (some a) h
  | .stamp v,some a => extracted (.stamp v) (some a) h
  | .single p n,some a => single p n a h
  | .rest b,some a => rest b a h
  | _,_ => none

def Attempt (h : World) : Subject → Option Address → Outcome Memory V → Prop
  | .early,none,out => Extracted .early none h out
  | .poison,some a,out => Extracted .poison (some a) h out
  | .stamp v,some a,out => Extracted (.stamp v) (some a) h out
  | .single p n,some a,out => Failed p n a h out
  | .rest b,some a,out => Rest b a h out
  | _,_,_ => False

def isReference (h : World) (id : ObjectId) :=
  decide (search h id Classes.constructorKey h.nodes.length =
    some (some ⟨1,.data (.object 0) true false true⟩))

def IsReference (h : World) (id : ObjectId) :=
  Search h id Classes.constructorKey h.nodes.length
    (some ⟨1,.data (.object 0) true false true⟩)

def readback (h : World) (a : Address) (expected : Text) : Option World := do
  let (.normal v,t) ← CompoundPrivate.read h a | none
  guard (decide (v = .primitive (.text expected)))
  return t

def observed (address : Option Address) (out : Outcome Memory V) : Expected → Option World
  | .type => do
    let .typeError := out.1 | none
    return out.2
  | .reference => do
    let .throwValue (.object id) := out.1 | none
    guard (isReference out.2 id)
    return out.2
  | .harness => do
    let .throwValue v := out.1 | none
    guard (Classes.isHarnessError out.2 (.throwValue v))
    return out.2
  | .stored v => do
    let .normal _ := out.1 | none
    let some a := address | none
    readback out.2 a v

def Observed (address : Option Address) (out : Outcome Memory V) : Expected → World → Prop
  | .type,t => out.1 = .typeError ∧ t = out.2
  | .reference,t => ∃ id, out.1 = .throwValue (.object id) ∧ IsReference out.2 id ∧ t = out.2
  | .harness,t => ∃ v, out.1 = .throwValue v ∧
      Classes.HarnessException out.2 (.throwValue v) ∧ t = out.2
  | .stored v,t => ∃ ret a, out.1 = .normal ret ∧ address = some a ∧
      CompoundPrivate.read out.2 a = some (.normal (.primitive (.text v)),t)

variable {h t : World} {s : Subject} {a : Address} {address : Option Address}
  {out : Outcome Memory V} {e : Expected} {v : Text}

theorem attempt_iff : attempt h s address = some out ↔ Attempt h s address out := by
  cases s <;> cases address
  all_goals first | exact extracted_iff | exact single_iff | exact rest_iff | skip
  all_goals constructor <;> intro impossible <;> cases impossible

theorem readback_iff : readback h a v = some t ↔
    CompoundPrivate.read h a = some (.normal (.primitive (.text v)),t) := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,read,ok⟩ := unpack ok
    cases tag <;> try cases ok
    obtain ⟨_,seen,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded seen)] at read
    exact read
  · intro ok
    refine repack ok ?_
    exact repack (by rw [decide_eq_true (Eq.refl _)];rfl) rfl

theorem observed_iff : observed address out e = some t ↔ Observed address out e t := by
  cases e with
  | type =>
    constructor
    · intro ok
      rw [observed] at ok
      split at ok
      · next same => cases ok;exact ⟨same,rfl⟩
      · cases ok
    · rintro ⟨same,rfl⟩
      rw [observed,same];rfl
  | reference =>
    constructor
    · intro ok
      rw [observed] at ok
      split at ok
      · next id same =>
        obtain ⟨_,seen,done⟩ := unpack ok
        cases done
        exact ⟨_,same,search_iff.mpr (of_decide_eq_true (guarded seen)),rfl⟩
      · cases ok
    · rintro ⟨_,same,seen,rfl⟩
      rw [observed,same]
      have valid : isReference _ _ = true := decide_eq_true (search_iff.mp seen)
      exact repack (by rw [valid];rfl) rfl
  | harness =>
    constructor
    · intro ok
      rw [observed] at ok
      split at ok
      · next v same =>
        obtain ⟨_,seen,done⟩ := unpack ok
        cases done
        exact ⟨_,same,(Classes.recognized_iff _ _).mp (guarded seen),rfl⟩
      · cases ok
    · rintro ⟨_,same,seen,rfl⟩
      rw [observed,same]
      exact repack (by rw [(Classes.recognized_iff _ _).mpr seen];rfl) rfl
  | stored v =>
    constructor
    · intro ok
      cases out with
      | mk tag u =>
        cases tag <;> cases address <;> try cases ok
        exact ⟨_,_,rfl,rfl,readback_iff.mp ok⟩
    · rintro ⟨_,_,same,rfl,seen⟩
      rw [observed,same]
      exact readback_iff.mpr seen
end JsProof.Test262.ClassPrivateOrder
