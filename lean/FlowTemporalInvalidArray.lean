import FlowTemporalInvalidRows

/-!
The source controls which of two allocations happens first. Preserve
both addresses, then use actual length and integer-indexed reads to
recover each row and its destructured binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInvalidComposition
open Objects Objects.Temporal TemporalInvalid
open Values (Text)
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalInvalid.Realm} {s : Site} {strict : Bool}
  {p : TemporalInvalid.Program} {v : V} {i j a : ObjectId} {x : Text}

open Assign (lengthKey indexKey)

def prepare (r : TemporalInvalid.Realm) (p : TemporalInvalid.Program) :
    Code S (ObjectId × ObjectId) :=
  if p.bindingFirst then
    (setup r p.binding).bind fun i => (array r p.rows).bind fun a => .done (i,a)
  else
    (array r p.rows).bind fun a => (setup r p.binding).bind fun i => .done (i,a)

theorem prepare_iff : Runs sys (prepare r p) w (i,a) t ↔ Initialize r w p i a t := by
  constructor
  · intro ran
    rw [prepare] at ran
    cases early : p.bindingFirst with
    | true =>
      rw [early,ite_eq_left rfl,Runs.bind_iff] at ran
      obtain ⟨_,_,one,tail⟩ := ran
      obtain ⟨_,_,two,done⟩ := Runs.bind_iff.mp tail
      cases done
      exact .early early (setup_iff.mp one) (array_iff.mp two)
    | false =>
      rw [early,ite_eq_right Bool.false_ne_true,Runs.bind_iff] at ran
      obtain ⟨_,_,one,tail⟩ := ran
      obtain ⟨_,_,two,done⟩ := Runs.bind_iff.mp tail
      cases done
      exact .late early (array_iff.mp one) (setup_iff.mp two)
  · intro ok
    cases ok with
    | early h one two =>
      rw [prepare,h,ite_eq_left rfl]
      exact Runs.bind (setup_iff.mpr one) (Runs.bind (array_iff.mpr two) .done)
    | late h one two =>
      rw [prepare,h,ite_eq_right Bool.false_ne_true]
      exact Runs.bind (array_iff.mpr one) (Runs.bind (setup_iff.mpr two) .done)

theorem prepare_preserves (ok : Initialize r w p i a t) : w.extendsHeap t := by
  cases ok with
  | early _ one two => exact World.append (setup_preserves one) (array_preserves two)
  | late _ one two => exact World.append (array_preserves one) (setup_preserves two)

theorem read_step {A : Type} {out : A} {k : Key} {f : Code S A} :
    Runs sys (seq (slot i k v) f) w out t ↔ Reads w.heap i k v ∧ Runs sys f w out t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,got,tail⟩
    obtain ⟨read,rfl⟩ := checked_iff.mp got
    exact ⟨read,tail⟩
  · rintro ⟨read,tail⟩
    exact ⟨_,slot_ok read,tail⟩

def unpack : Row → V → Code S Unit
  | .single x,v => ensure (decide (v = text x))
  | .pair x y,.object i =>
    seq (slot i lengthKey (num 2))
      (seq (slot i (indexKey 0) (text x)) (slot i (indexKey 1) (text y)))
  | .triple x y z,.object i =>
    seq (slot i lengthKey (num 3)) (seq (slot i (indexKey 0) (text x))
      (seq (slot i (indexKey 1) (text y)) (slot i (indexKey 2) (text z))))
  | _,_ => .blocked "expected a tuple object"

variable {row : Row} {n : Nat}

theorem unpack_iff :
    Runs sys (unpack row v) w () t ↔ Unpack w row v ∧ w = t := by
  constructor
  · intro ran
    cases row with
    | single =>
      obtain ⟨eq,rfl⟩ := ensure_iff.mp ran
      cases of_decide_eq_true eq
      exact ⟨.plain,rfl⟩
    | pair =>
      cases v with
      | object =>
        obtain ⟨len,more⟩ := read_step.mp ran
        obtain ⟨first,last⟩ := read_step.mp more
        obtain ⟨second,eq⟩ := checked_iff.mp last
        exact ⟨.tuple len first second,eq⟩
      | _ => cases ran
    | triple =>
      cases v with
      | object =>
        obtain ⟨len,more⟩ := read_step.mp ran
        obtain ⟨first,tail⟩ := read_step.mp more
        obtain ⟨second,last⟩ := read_step.mp tail
        obtain ⟨third,eq⟩ := checked_iff.mp last
        exact ⟨.three len first second third,eq⟩
      | _ => cases ran
  · rintro ⟨ok,rfl⟩
    cases ok with
    | plain => exact ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩
    | tuple len one two => exact read_step.mpr ⟨len,read_step.mpr ⟨one,slot_ok two⟩⟩
    | three len one two three =>
      exact read_step.mpr ⟨len,read_step.mpr ⟨one,read_step.mpr ⟨two,slot_ok three⟩⟩⟩

def readRow (p : TemporalInvalid.Program) (a : ObjectId) (n : Nat) (row : Row) : Code S Unit :=
  (load a (indexKey n)).bind fun v =>
    seq (unpack row v) (ensure (decide (row.shape = some p.pairs)))

theorem row_iff : Runs sys (readRow p a n row) w () t ↔
    ∃ v, Reads w.heap a (indexKey n) v ∧ Unpack w row v ∧
      row.shape = some p.pairs ∧ w = t := by
  rw [readRow,Runs.bind_iff]
  constructor
  · rintro ⟨v,_,got,tail⟩
    obtain ⟨rd,rfl⟩ := load_iff.mp got
    obtain ⟨_,one,two⟩ := seq_iff.mp tail
    obtain ⟨decoded,rfl⟩ := unpack_iff.mp one
    obtain ⟨shape,eq⟩ := ensure_iff.mp two
    exact ⟨v,rd,decoded,of_decide_eq_true shape,eq⟩
  · rintro ⟨v,read,decoded,shape,rfl⟩
    exact ⟨v,_,loaded read,seq_iff.mpr ⟨_,unpack_iff.mpr ⟨decoded,rfl⟩,
      ensure_iff.mpr ⟨decide_eq_true shape,rfl⟩⟩⟩

end JsProof.Test262.TemporalInvalidComposition
