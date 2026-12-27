import Test262ClassPrivateOrderTarget

/-!
The method closure, class-private name and receiver are obtained from
the existing class machine. Explicit .call({}) creates an ordinary
unbranded receiver. An uninitialized derived constructor has no receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)

open Classes.Stamp (Declared introduceAll)

def field := CompoundPrivate.field "field" true .undef
def body := CompoundPrivate.method "m" .ordinary {}

def Subject.classes : Subject → List Classes.Stamp.Decl
  | .early =>
    [⟨⟨"<base>",none,[]⟩,.implicit⟩,
     ⟨⟨"C",some "<base>",[field]⟩,.forward false⟩]
  | .stamp _ =>
    [⟨⟨"Base",none,[]⟩,.returnsArgument⟩,
     ⟨⟨"C",some "Base",[field,body]⟩,.implicit⟩]
  | _ => [⟨⟨"C",none,[field,body]⟩,.implicit⟩]

def Subject.derivedStart : Subject → Bool
  | .early => true
  | _ => false

def address (h : World) (owner : ObjectId) : Address := ⟨h.nodes.length,owner,"field"⟩

def enter (h : World) (d : Bool) : Option (Option Address × World) := do
  let cls ← Classes.lookup "C" h.extra.classes
  if d then return (none,h)
  let id ← Classes.publicMethod h cls.proto "m"
  let code ← Classes.lookup id h.extra.functions
  guard (decide (code.owner = cls.ctor))
  let t := (h.allocate {}).2
  let a := address h code.owner
  guard (decide (Classes.findSlot t a = none))
  return (some a,t)

def Entered (h : World) (d : Bool) (a : Option Address) (t : World) :=
  ∃ cls, Classes.lookup "C" h.extra.classes = some cls ∧
    if d then a = none ∧ t = h
    else ∃ id code, Classes.publicMethod h cls.proto "m" = some id ∧
      Classes.lookup id h.extra.functions = some code ∧ code.owner = cls.ctor ∧
      Classes.findSlot t (address h code.owner) = none ∧
      a = some (address h code.owner) ∧ t = (h.allocate {}).2

def Subject.setup (s : Subject) : Option (Option Address × World) := do
  let h ← introduceAll initial s.classes
  enter h s.derivedStart

def Enter (s : Subject) (a : Option Address) (h : World) :=
  ∃ t, Declared initial s.classes t ∧ Entered t s.derivedStart a h

variable {s : Subject} {h t : World} {d : Bool} {a : Option Address}

theorem declarations_iff {defs : List Classes.Stamp.Decl} :
    introduceAll h defs = some t ↔ Declared h defs t := by
  constructor
  · exact Classes.Stamp.declared
  · intro ok
    induction ok with
    | done => rfl
    | next decl _ ih => exact repack decl ih

theorem enter_iff : enter h d = some (a,t) ↔ Entered h d a t := by
  constructor
  · intro ok
    obtain ⟨_,cls,ok⟩ := unpack ok
    refine ⟨_,cls,?_⟩
    cases d with
    | true => cases ok;exact ⟨rfl,rfl⟩
    | false =>
      obtain ⟨_,id,ok⟩ := unpack ok
      obtain ⟨_,fn,ok⟩ := unpack ok
      obtain ⟨_,owner,ok⟩ := unpack ok
      obtain ⟨_,empty,done⟩ := unpack ok
      cases done
      exact ⟨_,_,id,fn,of_decide_eq_true (guarded owner),of_decide_eq_true (guarded empty),rfl,rfl⟩
  · rintro ⟨_,cls,ok⟩
    refine repack cls ?_
    cases d with
    | true => obtain ⟨rfl,rfl⟩ := ok;rfl
    | false =>
      obtain ⟨_,_,id,fn,owner,empty,rfl,rfl⟩ := ok
      refine repack id (repack fn ?_)
      exact repack (by rw [decide_eq_true owner];rfl) (repack (by rw [decide_eq_true empty];rfl) rfl)

theorem setup_iff : s.setup = some (a,h) ↔ Enter s a h := by
  constructor
  · intro ok
    obtain ⟨_,decl,entered⟩ := unpack ok
    exact ⟨_,declarations_iff.mp decl,enter_iff.mp entered⟩
  · rintro ⟨_,decl,entered⟩
    exact repack (declarations_iff.mpr decl) (enter_iff.mpr entered)

theorem Enter.missing {address : Address} (ok : Enter s (some address) h) :
    Classes.findSlot h address = none := by
  obtain ⟨_,_,_,_,entered⟩ := ok
  split at entered
  · cases entered.1
  · obtain ⟨_,_,_,_,_,absent,same,_⟩ := entered
    cases same
    exact absent
end JsProof.Test262.ClassPrivateOrder
