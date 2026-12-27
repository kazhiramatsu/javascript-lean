import Test262ClassPrivateFieldsRead

/-!
Construct a fresh instance and locate its private slot and method.
A static method is resolved on the constructor. A caught TypeError is
materialized before checking the inherited constructor identity.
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

structure Layout where
  label : String
  fn : String
  staticMethod : Bool
  initial : Datum

def Chain.layout (c : Chain) : Layout := ⟨c.label,c.fn,!c.nested,c.initial⟩
def Ratio.layout (q : Ratio) : Layout := ⟨"m","checkPrivateField",false,q.initial⟩

def Layout.decl (l : Layout) : Classes.ClassDecl :=
  ⟨"C",none,[CompoundPrivate.field l.label true l.initial,
    ⟨l.staticMethod,.method l.fn .ordinary {}⟩]⟩

def Layout.receiver (l : Layout) (i owner : ObjectId) :=
  if l.staticMethod then owner else i

def Layout.start (l : Layout) : Option (Address × World) := do
  let (.normal (),installed) ← Classes.declare applyCode ClassPrivateBase.standard l.decl | none
  let (.normal i,h) ← Classes.construct applyCode installed "C" | none
  let owner ← Classes.bound h "C"
  let method ← Classes.publicMethod h (l.receiver i owner) l.fn
  let code ← Classes.lookup method h.extra.functions
  guard (decide (code.owner = owner))
  let a : Address := ⟨i,owner,l.label⟩
  guard (decide (Classes.findSlot h a = some (.field l.initial)))
  return (a,h)

def Ready (l : Layout) (a : Address) (h : World) :=
  ∃ installed fn code, Classes.declare applyCode ClassPrivateBase.standard l.decl =
      some (.normal (),installed) ∧
    Classes.construct applyCode installed "C" = some (.normal a.receiver,h) ∧
    Classes.bound h "C" = some a.owner ∧
    Classes.publicMethod h (l.receiver a.receiver a.owner) l.fn = some fn ∧
    Classes.lookup fn h.extra.functions = some code ∧ code.owner = a.owner ∧
    a.label = l.label ∧ Classes.findSlot h a = some (.field l.initial)

def ctor : Found := ⟨1,.data (.object 0) true false true⟩

def caught (h : World) : Option World := do
  let t := ClassPrivateBase.materialize h
  guard (decide (search t h.nodes.length Classes.constructorKey t.nodes.length = some (some ctor)))
  return t

def Caught (h t : World) :=
  t = ClassPrivateBase.materialize h ∧
    Search t h.nodes.length Classes.constructorKey t.nodes.length (some ctor)

def conclude : Expect → Classes.Computed → Option World
  | .type,(.typeError,h) => caught h
  | .same d,(.normal value,h) => do guard (decide (value = d));return h
  | _,_ => none

def Observes : Expect → Classes.Computed → World → Prop
  | .type,(.typeError,h),t => Caught h t
  | .same d,(.normal value,h),t => value = d ∧ h = t
  | _,_,_ => False

variable {l : Layout} {a : Address} {h t : World} {expect : Expect} {out : Classes.Computed}

theorem start_iff : l.start = some (a,h) ↔ Ready l a h := by
  constructor
  · intro ok
    obtain ⟨⟨tag,_⟩,decl,rest⟩ := unpack ok
    cases tag with
    | typeError | throwValue => cases rest
    | normal v =>
      cases v
      obtain ⟨⟨c,_⟩,made,ok⟩ := unpack rest
      cases c with
      | typeError | throwValue => cases ok
      | normal i =>
        obtain ⟨owner,bound,ok⟩ := unpack ok
        obtain ⟨_,read,ok⟩ := unpack ok
        obtain ⟨_,lookup,ok⟩ := unpack ok
        obtain ⟨_,same,ok⟩ := unpack ok
        obtain ⟨_,slot,done⟩ := unpack ok
        cases done
        exact ⟨_,_,_,decl,made,bound,read,lookup,of_decide_eq_true (guarded same),
          rfl,of_decide_eq_true (guarded slot)⟩
  · rintro ⟨_,_,_,decl,made,bound,read,lookup,same,label,slot⟩
    have eq : (⟨a.receiver,a.owner,l.label⟩ : Address) = a := by rw [← label]
    unfold Layout.start
    refine repack decl (repack made (repack bound (repack read (repack lookup ?_))))
    dsimp only
    rw [decide_eq_true same,eq,decide_eq_true slot];rfl

theorem caught_iff : caught h = some t ↔ Caught h t := by
  constructor
  · intro ok
    obtain ⟨_,checked,done⟩ := unpack ok
    cases done
    exact ⟨rfl,search_iff.mpr (of_decide_eq_true (guarded checked))⟩
  · rintro ⟨rfl,search⟩
    unfold caught
    dsimp only
    rw [decide_eq_true search.run];rfl

theorem Caught.constructor (ok : Caught h t) (call : Calls Memory) :
    Get call t h.nodes.length Classes.constructorKey (.object h.nodes.length) t.nodes.length
      (.normal (.object 0),t) :=
  ⟨_,ok.2,.data⟩

theorem conclude_iff : conclude expect out = some t ↔ Observes expect out t := by
  obtain ⟨tag,h⟩ := out
  cases expect <;> cases tag
  all_goals first | exact caught_iff | (constructor <;> intro bad <;> cases bad) | skip
  rw [conclude,Observes]
  constructor
  · intro ok
    obtain ⟨_,checked,done⟩ := unpack ok
    cases done
    exact ⟨of_decide_eq_true (guarded checked),rfl⟩
  · rintro ⟨rfl,rfl⟩;rw [decide_eq_true rfl];rfl
end JsProof.Test262.ClassPrivateFields
