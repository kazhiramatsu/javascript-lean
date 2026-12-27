import Test262ClassPrivateMembersObserve

/-!
The private entry is installed on the receiver, the public method
on the prototype, and the optional ordinary string-valued name on the
receiver as a fresh field. Activation retrieves the public method
and the lexical owner of its private reference.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Legacy (Side)

def Member.methodKind : Member → Classes.MethodKind
  | .getter _ => .getter
  | .method _ => .hidden
  | .setter => .setter

def Member.body : Member → Classes.Body
  | .getter d | .method d => { result := .value (.literal d) }
  | .setter => {}

def Member.slot : Member → ObjectId → Slot
  | .getter _,id => .getter id
  | .method _,id => .method id
  | .setter,id => .setter id

def Member.select : Member → Slot → Option ObjectId
  | .getter _,.getter id | .method _,.method id | .setter,.setter id => some id
  | _,_ => none

theorem Member.select_iff {m : Member} {s : Slot} {id : ObjectId} :
    m.select s = some id ↔ s = m.slot id := by
  cases m <;> cases s <;> constructor <;> intro eq <;> cases eq <;> rfl

def Program.fields (p : Program) : List Classes.Element :=
  match p.computed with
  | none => []
  | some d => [CompoundPrivate.field "#m" false d]

def Program.tail (p : Program) : Classes.Body := { result := .value (.literal p.returned) }

def Program.decl (p : Program) : Classes.ClassDecl :=
  let hidden := CompoundPrivate.method "m" p.member.methodKind p.member.body
  let check := CompoundPrivate.method p.member.checkName .ordinary p.tail
  ⟨"C",none,hidden::p.fields ++ [check]⟩

def Program.enter (p : Program) : Option (Address × World) := do
  let (.normal (),installed) ← Classes.declare CompoundPrivate.applyCode Classes.empty p.decl | none
  let (.normal i,h) ← Classes.construct CompoundPrivate.applyCode installed "C" | none
  let check ← Classes.publicMethod h i p.member.checkName
  let code ← Classes.lookup check h.extra.functions
  let a : Address := ⟨i,code.owner,"m"⟩
  let slot ← Classes.findSlot h a
  let fn ← p.member.select slot
  let worker ← Classes.lookup fn h.extra.functions
  guard (decide (worker.owner = code.owner))
  guard (decide (worker.body = p.member.body))
  guard (decide (code.body = p.tail))
  return (a,h)

def Installed (p : Program) (a : Address) (h : World) : Prop :=
  ∃ installed check code fn worker,
    Classes.declare CompoundPrivate.applyCode Classes.empty p.decl = some (.normal (),installed) ∧
    Classes.construct CompoundPrivate.applyCode installed "C" = some (.normal a.receiver,h) ∧
    Classes.publicMethod h a.receiver p.member.checkName = some check ∧
    Classes.lookup check h.extra.functions = some code ∧ code.owner = a.owner ∧
    a.label = "m" ∧ Classes.findSlot h a = some (p.member.slot fn) ∧
    Classes.lookup fn h.extra.functions = some worker ∧ worker.owner = code.owner ∧
    worker.body = p.member.body ∧ code.body = p.tail

variable {p : Program} {a : Address} {h : World}

theorem enter_iff : p.enter = some (a,h) ↔ Installed p a h := by
  constructor
  · intro ok
    obtain ⟨⟨out,installed⟩,decl,next⟩ := unpack ok
    cases out with
    | typeError | throwValue => cases next
    | normal v =>
      cases v
      obtain ⟨⟨c,t⟩,made,ok⟩ := unpack next
      cases c with
      | typeError | throwValue => cases ok
      | normal i =>
        obtain ⟨_,read,ok⟩ := unpack ok
        obtain ⟨_,closed,ok⟩ := unpack ok
        obtain ⟨slot,hit,ok⟩ := unpack ok
        obtain ⟨fn,select,ok⟩ := unpack ok
        obtain ⟨_,chosen,ok⟩ := unpack ok
        obtain ⟨_,owner,ok⟩ := unpack ok
        obtain ⟨_,body,ok⟩ := unpack ok
        obtain ⟨_,tail,done⟩ := unpack ok
        cases done
        rw [Member.select_iff.mp select] at hit
        exact ⟨_,_,_,_,_,decl,made,read,closed,rfl,rfl,hit,chosen,
          of_decide_eq_true (guarded owner), of_decide_eq_true (guarded body),of_decide_eq_true (guarded tail)⟩
  · rintro ⟨_,_,code,fn,_,decl,made,read,closed,owner,label,hit,chosen,matchOwner,body,tail⟩
    have eq : (⟨a.receiver,code.owner,"m"⟩ : Address) = a := by rw [owner,← label]
    have placed : Classes.findSlot h ⟨a.receiver,code.owner,"m"⟩ = some (p.member.slot fn) :=
      by rw [eq,hit]
    unfold Program.enter
    refine repack decl (repack made (repack read (repack closed (repack placed
      (repack (Member.select_iff.mpr rfl) (repack chosen ?_))))))
    rw [decide_eq_true matchOwner,decide_eq_true body,decide_eq_true tail,eq];rfl

theorem Installed.member (ok : Installed p a h) :
    ∃ fn code, Classes.findSlot h a = some (p.member.slot fn) ∧
      Classes.lookup fn h.extra.functions = some code ∧ code.owner = a.owner ∧
      code.body = p.member.body := by
  obtain ⟨_,_,_,fn,code,_,_,_,_,owner,_,hit,closed,eq,body,_⟩ := ok
  exact ⟨fn,code,hit,closed,eq.trans owner,body⟩

theorem field_preserves {i : ObjectId} {label : String} {d : Descriptor} {t : World}
    (added : Classes.define h i label d = some t) (a : Address) :
    Classes.findSlot t a = Classes.findSlot h a := by
  obtain ⟨_,_,next⟩ := unpack added
  obtain ⟨_,_,done⟩ := unpack next
  cases done
  rfl
end JsProof.Test262.ClassPrivateMembers
