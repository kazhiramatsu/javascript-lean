import Test262ClassPrivateFieldsReady

/-!
An initially installed private field supplies an exact numeric dividend.
The constant computed key denotes a distinct ordinary public field. Its
initialization is the last action on the fresh instance before any
call to the public check method.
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

def Ratio.finish (q : Ratio) (a : Address) (h : World) : Option (Datum × World) := do
  let (.normal d,t) ← Classes.privateRead applyCode h a | none
  let value ← Classes.scaled true d q.divisor
  let u ← Classes.define t a.receiver "#m" (.fresh (.primitive value))
  return (value,u)

def Filled (q : Ratio) (a : Address) (h : World) (value : Datum) (t : World) :=
  Classes.scaled true q.initial q.divisor = some value ∧
    Classes.define h a.receiver "#m" (.fresh (.primitive value)) = some t

def Ratio.run (q : Ratio) : Option World := do
  let (a,h) ← q.layout.start
  let (_,t) ← q.finish a h
  let fn ← Classes.publicMethod t a.receiver q.layout.fn
  let code ← Classes.lookup fn t.extra.functions
  guard (decide (code.owner = a.owner))
  guard (q.checks.all (ClassPrivateMembers.check t a.receiver))
  let u ← ClassPrivateMembers.ask (Classes.privateRead applyCode t a) q.expected
  guard (decide (q.returned = q.result))
  return u

def Divided (q : Ratio) (t : World) :=
  ∃ a h value fn code, Ready q.layout a h ∧ Filled q a h value t ∧
    Classes.publicMethod t a.receiver q.layout.fn = some fn ∧
    Classes.lookup fn t.extra.functions = some code ∧ code.owner = a.owner ∧
    Verified t a.receiver q.checks ∧ q.initial = q.expected ∧ q.returned = q.result

variable {q : Ratio} {a : Address} {h t u : World} {value d : Datum}

theorem Ready.field {l : Layout} (ok : Ready l a h) :
    Classes.findSlot h a = some (.field l.initial) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,slot⟩ := ok
  exact slot

theorem Ready.read {l : Layout} (ok : Ready l a h) :
    Classes.privateRead applyCode h a = some (.normal l.initial,h) := by
  rw [Classes.privateRead,ok.field]

theorem finish_iff (entry : Ready q.layout a h) :
    q.finish a h = some (value,t) ↔ Filled q a h value t := by
  constructor
  · intro ok
    obtain ⟨_,read,ok⟩ := unpack ok
    cases Option.some.inj (entry.read.symm.trans read)
    obtain ⟨_,scale,ok⟩ := unpack ok
    obtain ⟨_,defined,done⟩ := unpack ok
    cases done
    exact ⟨scale,defined⟩
  · rintro ⟨scale,defined⟩
    exact repack entry.read (repack scale (repack defined rfl))

theorem Filled.exact (ok : Filled q a h value t) :
    ∃ dividend quotient, Classes.Whole q.initial dividend ∧
      Classes.Whole (.number (.ofNat q.divisor)) q.divisor ∧ Classes.Whole value quotient ∧
      0 < q.divisor ∧ quotient * q.divisor = dividend := Classes.scaled_exact ok.1

theorem Filled.read (ok : Filled q a h value t) (entry : Ready q.layout a h) :
    Classes.privateRead applyCode t a = some (.normal q.initial,t) := by
  rw [Classes.privateRead,ClassPrivateMembers.field_preserves ok.2 a,entry.field];rfl

theorem Filled.public (ok : Filled q a h value t) :
    ∃ o, t.node a.receiver = some o ∧
      o.own ClassPrivateMembers.name = some (.fresh (.primitive value)) := by
  obtain ⟨o,node,more⟩ := unpack ok.2
  obtain ⟨_,read,done⟩ := unpack more
  have keyRead : Classes.nameKey "#m" = some ClassPrivateMembers.name := by rfl
  cases Option.some.inj (keyRead.symm.trans read)
  cases done
  exact ⟨_,Heap.node_setNode node _,o.own_put _ _⟩

theorem divided_iff : q.run = some t ↔ Divided q t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,start,ok⟩ := unpack ok
    have entry := start_iff.mp start
    obtain ⟨⟨_,_⟩,field,ok⟩ := unpack ok
    have filled := (finish_iff entry).mp field
    obtain ⟨_,fn,ok⟩ := unpack ok
    obtain ⟨_,code,ok⟩ := unpack ok
    obtain ⟨_,owner,ok⟩ := unpack ok
    obtain ⟨_,checks,ok⟩ := unpack ok
    obtain ⟨_,ran,ok⟩ := unpack ok
    obtain ⟨_,returned,done⟩ := unpack ok
    cases done
    obtain ⟨same,heaps⟩ := Prod.mk.inj (Option.some.inj
      ((filled.read entry).symm.trans (ClassPrivateMembers.ask_iff.mp ran)))
    cases heaps
    exact ⟨_,_,_,_,_,entry,filled,fn,code,of_decide_eq_true (guarded owner),
      ClassPrivateMembers.verified_iff.mp (guarded checks),Completion.normal.inj same,
      of_decide_eq_true (guarded returned)⟩
  · rintro ⟨_,_,_,_,_,entry,filled,fn,code,owner,checks,same,ret⟩
    have hit := filled.read entry
    rw [same] at hit
    unfold Ratio.run
    refine repack (start_iff.mpr entry) (repack ((finish_iff entry).mpr filled)
      (repack fn (repack code ?_)))
    exact repack (by rw [decide_eq_true owner];rfl)
      (repack (by rw [ClassPrivateMembers.verified_iff.mpr checks];rfl)
        (repack (ClassPrivateMembers.ask_iff.mpr hit) (by rw [decide_eq_true ret];rfl)))
end JsProof.Test262.ClassPrivateFields
