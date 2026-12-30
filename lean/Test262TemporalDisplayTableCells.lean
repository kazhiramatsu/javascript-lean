import Test262TemporalDisplayTableBindings

/-!
Construct every inner array before the loop enters its first
iteration. Keep both object identities in each cell. A later property
read must be justified using the state of that iteration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayTable
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalInvalid (Realm Site Live text)
open TemporalPrecision (Entries Bag Pristine)
open TemporalStringPrecision (Saved Bound site)
open TemporalFractionalDigits (Address Known Names Query Observed)
open TemporalTypes (Available)
open TemporalLex (Reader take word string endTest)
open TemporalFractionalDigits (addName initial Created)

structure Cell where
  row : Row
  payload : Payload
  receiver : ObjectId
  entry : ObjectId
  body : List Call

def Cell.ref (c : Cell) : V := .object c.entry

def Ready (r : Realm) (f : Family) (m : Mode) (w : World S) (c : Cell) :=
  c.payload.family = f ∧ Saved r w c.payload c.receiver ∧
  Available w c.entry (c.row.values c.receiver).length 0 (c.row.values c.receiver) ∧
  calls m c.row = some c.body ∧ c.body.all (Call.test c.payload) = true

inductive Built (strict : Bool) (r : Realm) (d : Address) (ns : Names) :
    World S → List Row → World S → List Cell → Prop where
  | done {w} : Built strict r d ns w [] w []
  | more {w u t z : World S} {i j v body xs cs} {x : Row} :
      x.arg.evaluate ns = some v → Selected strict r d w v x.arg i u →
      TemporalTypes.Literal r u (x.values i) j t → Built strict r d ns t xs z cs →
      Built strict r d ns w (x::xs) z (⟨x,v,i,j,body⟩::cs)

variable {S : Type} {r : Realm} {w u t : World S} {f : Family} {strict : Bool}
  {fn i j a : ObjectId} {d : Address} {ns out : Names} {v : Payload} {x : Row} {m : Mode}

theorem Ready.keep {c : Cell} (ready : Ready r f m w c) (ext : w.extendsHeap t) : Ready r f m t c :=
  ⟨ready.1,ready.2.1.keep ext,ready.2.2.1.later ext,ready.2.2.2⟩

theorem make {xs : List Row} (live : Live r (site f) w) (known : Known d strict r f w ns)
    (ok : xs.all (good f ns m) = true) :
    ∃ t cs, Built strict r d ns w xs t cs ∧ w.extendsHeap t ∧ cs.length = xs.length ∧
      ∀ c ∈ cs, Ready r f m t c := by
  induction xs generalizing w with
  | nil => exact ⟨_,[],.done,World.unchanged _,rfl,by intro c mem; cases mem⟩
  | cons row xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    unfold good at head
    cases hit : row.arg.evaluate ns with
    | none => rw [hit] at head; cases head
    | some value =>
      rw [hit] at head
      obtain ⟨family,callsOK⟩ := Bool.and_eq_true_iff.mp head
      cases list : calls m row with
      | none => rw [list] at callsOK; cases callsOK
      | some body =>
        rw [list] at callsOK
        obtain ⟨i,u,formed,saved,first⟩ := select live known (of_decide_eq_true family) hit
        have short : (row.values i).length ≤ Arrays.maxLength := by
          unfold Row.values
          cases row.full
          · exact (by decide : 2 ≤ Arrays.maxLength)
          · exact (by decide : 3 ≤ Arrays.maxLength)
        obtain ⟨j,t,arr,slots,second⟩ := TemporalTypes.literal r u short
        have grow := World.append first second
        obtain ⟨z,cs,rest,more,length,used⟩ := ih (live.preserved grow) (known.keep grow) tail
        refine ⟨_,⟨row,value,i,j,body⟩::cs,.more hit formed arr rest,World.append grow more,?_,?_⟩
        · rw [List.length_cons,List.length_cons,length]
        intro c mem
        cases mem with
        | head =>
          exact ⟨of_decide_eq_true family,saved.keep (World.append second more),slots.later more,
            list,callsOK⟩
        | tail _ later => exact used c later

end JsProof.Test262.TemporalDisplayTable
