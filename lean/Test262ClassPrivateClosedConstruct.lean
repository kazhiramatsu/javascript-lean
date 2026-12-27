import Test262ClassPrivateClosedReceiver

/-!
The first construction and public method call must satisfy sameValue.
The second construction must finish normally on a distinct, nonextensible
receiver. Both private writes and the final heap are retained.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateClosed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

def construct (s : Style) (l : Layout) (n : Nat) (closed : Bool) (h : World) :
    Option (ObjectId × World) := do
  let (i,t) := select s closed h l.cls.proto
  return (i,← installWrite t i l.cls.ctor n)

def Constructed (s : Style) (l : Layout) (n : Nat) (closed : Bool) (h : World)
    (i : ObjectId) (t : World) : Prop :=
  ∃ before o, select s closed h l.cls.proto = (i,before) ∧
    Selected closed h l.cls.proto s i before ∧ h.node i = none ∧
    Updated before i l.cls.ctor n t ∧ t.node i = some o ∧ o.extensible = !closed

variable {h t : World} {s : Style} {l : Layout} {i : ObjectId} {n : Nat} {closed : Bool}

theorem construct_iff :
    construct s l n closed h = some (i,t) ↔ Constructed s l n closed h i t := by
  unfold construct
  cases choice : select s closed h l.cls.proto with
  | mk id v =>
    constructor
    · intro ok
      obtain ⟨_,installed,done⟩ := unpack ok
      cases done
      have step := update_iff.mp installed
      obtain ⟨route,fresh,o,node,openNow⟩ := selected choice
      obtain ⟨_,_,_,_,_,_,_,same⟩ := step
      exact ⟨_,_,choice,route,fresh,update_iff.mp installed,
        by rw [Heap.node,same]; exact node,openNow⟩
    · rintro ⟨_,_,atReceiver,_,_,step,_⟩
      rw [choice] at atReceiver
      cases atReceiver
      exact repack (update_iff.mpr step) rfl

def Style.callSite (l : Layout) (i : ObjectId) : Style → ObjectId
  | .inherited => i
  | .returned => l.cls.ctor

def Style.arguments (i : ObjectId) : Style → List V
  | .inherited => []
  | .returned => [.object i]

def readVal (l : Layout) (h : World) (self : ObjectId) (args : List V) :
    Option Classes.Computed := do
  let id ← match args with
    | [] => some self
    | [.object i] => some i
    | _ => none
  Classes.privateRead (Classes.applyCode 1) h (address id l.cls.ctor)

theorem resolves (s : Style) (l : Layout) (i : ObjectId) (h : World) :
    readVal l h (s.callSite l i) (s.arguments i) =
      Classes.privateRead (Classes.applyCode 1) h (address i l.cls.ctor) := by
  cases s <;> rfl

def observe (s : Style) (l : Layout) (h : World) (i : ObjectId) (n : Nat) : Option Unit := do
  let id ← Classes.publicMethod h (s.callSite l i) "val"
  guard (decide (id = l.fn))
  let (.normal v,_) ← readVal l h (s.callSite l i) (s.arguments i) | none
  guard (decide (v = value n))

def Observed (s : Style) (l : Layout) (h : World) (i : ObjectId) (n : Nat) : Prop :=
  Classes.publicMethod h (s.callSite l i) "val" = some l.fn ∧
  readVal l h (s.callSite l i) (s.arguments i) = some (.normal (value n),h)

theorem observed_iff {u : World} {want : Nat}
    (built : Constructed s l n closed h i u) :
    observe s l u i want = some () ↔ Observed s l u i want := by
  obtain ⟨_,_,_,_,_,step,_⟩ := built
  obtain ⟨_,_,_,_,_,read,_⟩ := step
  constructor
  · intro ok
    obtain ⟨_,fn,ok⟩ := unpack ok
    obtain ⟨_,matchesFn,ok⟩ := unpack ok
    rw [resolves,read] at ok
    have same : value n = value want := of_decide_eq_true (guarded ok)
    rw [of_decide_eq_true (guarded matchesFn)] at fn
    exact ⟨fn,by rw [resolves,read,same]⟩
  · rintro ⟨method,read⟩
    exact repack method (repack (x := ()) (by rw [decide_eq_true (Eq.refl _)];rfl)
      (repack read (by
        change guard (decide (value want = value want) = true) = some ()
        rw [decide_eq_true (Eq.refl _)]
        rfl)))
end JsProof.Test262.ClassPrivateClosed
