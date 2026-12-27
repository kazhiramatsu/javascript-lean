import Test262ClassPrivateMembersSetter

/-!
Read and invoke the selected private closure with its actual receiver.
A setter writes a separate public backing property, which is read
again after the assignment. The returned value of a setter is ignored.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Legacy (Side)

def ask (run : Option Classes.Computed) (expected : Datum) : Option World := do
  let (.normal value,t) ← run | none
  guard (decide (value = expected))
  return t

def exercise (m : Member) (h : World) (a : Address) (arg : Option Datum)
    (expected : Datum) : Option World := do
  match m,arg with
  | .getter _,none => ask (Classes.privateRead CompoundPrivate.applyCode h a) expected
  | .method _,none => ask (Classes.privateCall CompoundPrivate.applyCode h a .undef) expected
  | .setter,some input =>
    let t ← ask (Classes.privateWrite setter h a input) input
    guard (decide (observe t a.receiver backing .read = some (.primitive expected)))
    return t
  | _,_ => none

def Performed (m : Member) (h : World) (a : Address) (arg : Option Datum)
    (expected : Datum) (t : World) : Prop :=
  match m,arg with
  | .getter d,none | .method d,none => d = expected ∧ h = t
  | .setter,some input => Stored h a.receiver input t ∧
      Observed t a.receiver backing .read (.primitive expected)
  | _,_ => False

variable {p : Program} {a : Address} {h t : World} {arg : Option Datum}
  {expected d : Datum} {m : Member} {i : ObjectId}

theorem ask_iff {run : Option Classes.Computed} :
    ask run expected = some t ↔ run = some (.normal expected,t) := by
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,ran,rest⟩ := unpack ok
    cases out with
    | typeError | throwValue => cases rest
    | normal x =>
      obtain ⟨_,checked,done⟩ := unpack rest
      cases done
      have eq := of_decide_eq_true (guarded checked)
      rw [eq] at ran
      exact ran
  · intro ok
    rw [ask]
    exact repack ok (by dsimp only;rw [decide_eq_true rfl];rfl)

theorem exercise_iff (entry : Installed p a h) :
    exercise p.member h a arg expected = some t ↔ Performed p.member h a arg expected t := by
  obtain ⟨fn,code,slot,closed,_,body⟩ := entry.member
  cases which : p.member <;> rw [which,Member.slot] at slot <;> rw [which,Member.body] at body
  · cases arg with
    | none =>
      rw [exercise,ask_iff,Classes.privateRead,slot,Performed]
      dsimp only
      rw [CompoundPrivate.applyCode,Classes.lexical_receiver _ _ _ _ _ _ closed,body]
      constructor
      · intro eq;cases eq;exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩;rfl
    | some => constructor <;> intro bad <;> cases bad
  · cases arg with
    | none =>
      rw [exercise,ask_iff,Classes.privateCall,slot,Performed]
      dsimp only
      rw [CompoundPrivate.applyCode,Classes.lexical_receiver _ _ _ _ _ _ closed,body]
      constructor
      · intro eq;cases eq;exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩;rfl
    | some => constructor <;> intro bad <;> cases bad
  · cases arg with
    | none => constructor <;> intro bad <;> cases bad
    | some input =>
      constructor
      · intro ok
        obtain ⟨_,applied,ok⟩ := unpack ok
        obtain ⟨_,valid,done⟩ := unpack ok
        cases done
        exact ⟨(setter_iff slot).mp (ask_iff.mp applied),
          observe_iff.mp (of_decide_eq_true (guarded valid))⟩
      · rintro ⟨effect,observed⟩
        rw [exercise]
        exact repack (ask_iff.mpr ((setter_iff slot).mpr effect))
          (by rw [decide_eq_true (observe_iff.mpr observed)];rfl)

theorem Performed.kept (ok : Performed m h a arg expected t) :
    t.extra = h.extra ∧ ∀ b, Classes.findSlot t b = Classes.findSlot h b := by
  cases m <;> cases arg <;> rw [Performed] at ok
  all_goals first
    | exact False.elim ok
    | exact ⟨congrArg Heap.extra ok.2.symm,fun b => congrArg (fun u => Classes.findSlot u b) ok.2.symm⟩
    | exact ⟨ok.1.frame.1,ok.1.kept⟩

theorem Stored.readback (wrote : Stored h i d t)
    (read : Observed t i backing .read (.primitive expected)) : d = expected := by
  obtain ⟨_,_,_,_,_,_,node,hit,_⟩ := wrote.frame
  obtain ⟨_,_,_,seen,eq⟩ := read
  generalize t.nodes.length = n at seen
  cases seen with
  | own there found =>
    cases Option.some.inj (there.symm.trans node)
    cases Option.some.inj (found.symm.trans hit)
    cases eq
    rfl
  | missing there empty _ | parent there empty _ _ =>
    cases Option.some.inj (there.symm.trans node)
    rw [empty] at hit
    cases hit
end JsProof.Test262.ClassPrivateMembers
