import Test262StackTableRow

/-!
Capture all instance identities before writing to the first. Later allocations preserve each older receiver. The receiver IDs strictly increase, even across the two constructor types allocating extra inner errors. The final unbranded control follows the table traversal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackTable
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

open StackAccess (setStack)

open StackGuard (Hooks distinct_home)
open ErrorCause (trial distinct)

open StackData (Spec One Parents Round trip)
open ErrorIdentity (kinds)
open StackNative (Born born Args atPrototype)

inductive Table : Store → List K → Store → List Row → Prop where
  | done : Table h [] h []
  | more : Born h k true i u → Table u rest t rows → Table h (k::rest) t (metadata k i::rows)

theorem Table.length (ok : Table h ks t rows) : rows.length = ks.length := by
  induction ok with
  | done => rfl
  | more _ _ ih => exact congrArg Nat.succ ih

theorem Table.after (ok : Table h ks t rows) : Extends h t := by
  induction ok with
  | done => exact .refl _
  | more first _ rest => exact first.keeps.trans rest

theorem Table.fresh (ok : Table h ks t rows) (mem : r ∈ rows) : h.nodes.length ≤ r.id := by
  induction ok with
  | done => cases mem
  | more a _ ih =>
    rcases List.mem_cons.mp mem with rfl|next
    · exact a.fresh.1
    · exact Nat.le_trans a.keeps.size (ih next)

theorem Table.ordered (ok : Table h ks t rows) :
    rows.Pairwise (fun a b => a.id < b.id) := by
  induction ok with
  | done => exact .nil
  | more first rest ih =>
    exact .cons (fun _ mem => Nat.lt_of_lt_of_le first.fresh.2 (rest.fresh mem)) ih

theorem table (ready : Frame h) (ks : List K) : ∃ t rows, Table h ks t rows ∧ Frame t := by
  induction ks generalizing h with
  | nil => exact ⟨_,_,.done,ready⟩
  | cons k ks ih =>
    obtain ⟨i,u,first⟩ := born ready k true
    obtain ⟨t,rows,more,after⟩ := ih first.frame
    exact ⟨_,_,.more first more,after⟩

theorem parent (ready : Frame h) (fresh : start.nodes.length ≤ i) (k : K) :
    Parents h i (some (atPrototype k)) := by
  cases k with
  | basic f => exact StackData.basic ready fresh f
  | aggregate =>
    exact StackData.ancestor ready fresh (o:=Target.here.prototypeObject .aggregate)
      rfl (StackData.toHome ready fresh)
  | suppressed =>
    exact StackData.ancestor ready fresh (o:=Target.here.prototypeObject .suppressed)
      rfl (StackData.toHome ready fresh)

theorem instanceRow (ready : Frame h) (made : Born h k true i u) (growth : Extends u t)
    (final : Frame t) (accept : Agrees x) : Verified t x (metadata k i) := by
  have later := Nat.le_trans ready.size made.fresh.1
  obtain ⟨a,b,_,rfl,_,_,_,_,node⟩ := made.input
  have ext : (a.object (i+1)).extensible = true := by cases a <;> rfl
  have path : Parents t i (a.object (i+1)).prototype := by
    rw [(StackNative.attached a _).1];exact parent final later _
  exact verify accept (trip (growth.keeps _ _ node) (distinct_home later) ext
    (StackNative.attached a _).2.2 path _)

theorem Table.visited (ok : Table h ks t rows) (ready : Frame h) (final : Frame t)
    (accept : Agrees x) : Visits t x rows := by
  induction ok with
  | done => exact .done
  | more first rest ih =>
    exact .more (instanceRow ready first rest.after final accept) (ih first.frame final)

def Instances (x tail : One) := ∃ t rows, Table start ErrorIdentity.kinds t rows ∧ Frame t ∧
    rows.length = 9 ∧ rows.Pairwise (fun a b => a.id < b.id) ∧ Visits t x rows ∧
    ∃ u, StackData.Tested t .plain tail.value u ∧ tail.expected = Spec.fresh tail.value ∧ Frame u

theorem instances (ok : Agrees x) (plain : tail.expected = Spec.fresh tail.value) :
    Instances x tail := by
  obtain ⟨t,rows,built,frame⟩ := table initial ErrorIdentity.kinds
  obtain ⟨u,done,last⟩ := StackData.one frame .plain tail.value
  exact ⟨_,_,built,frame,built.length,built.ordered,built.visited initial frame ok,_,done,plain,last⟩

end JsProof.Test262.StackTable
