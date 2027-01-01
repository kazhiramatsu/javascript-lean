import FlowTemporalMatrixTake

/-!
Private rest-array writes are sequenced after successful element reads.
Publish the array only after the final iterator result reports done.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

open ArrayCallback.Dense (buffer)
open Assign (indexKey)

def collect (r : Host) (i : ObjectId) : Nat → List V → List V → Plan S
  | n,_,[] => next r.prior i n none
  | n,acc,x::xs =>
    seq (next r.prior i n (some x)) <|
      before (fun _ _ => Arrays.writeElement (buffer (some r.arrayProto) acc)
        acc.length true (indexKey acc.length) x = (true,buffer (some r.arrayProto) (acc ++ [x])))
        (collect r i (n+1) (acc ++ [x]) xs)

theorem collect_iff : Pass (collect r i k acc vs) w a t b ↔
    TemporalMatrix.Collect r i k acc vs w t ∧ b = a := by
  induction vs generalizing k w acc with
  | nil =>
    rw [collect,stop_iff]
    constructor
    · rintro ⟨done,eq⟩; exact ⟨.stop done,eq⟩
    · rintro ⟨h,eq⟩; cases h with
      | stop done => exact ⟨done,eq⟩
  | cons x xs ih =>
    rw [collect,seq_iff]
    constructor
    · rintro ⟨m,l,read,rest⟩
      obtain ⟨yes,rfl⟩ := yield_iff.mp read
      obtain ⟨write,last⟩ := before_iff.mp rest
      obtain ⟨tail,eq⟩ := ih.mp last
      exact ⟨.next yes write tail,eq⟩
    · rintro ⟨h,eq⟩
      cases h with
      | next yes write tail => exact ⟨_,_,yield_iff.mpr ⟨yes,rfl⟩,
          before_iff.mpr ⟨write,ih.mpr ⟨tail,eq⟩⟩⟩

def spread (r : Host) (i : ObjectId) (front rest : List V) (j : ObjectId) : Plan S :=
  seq (start r.prior i) <| seq (take r i 0 front) <|
    before (fun _ _ => Arrays.literal (some r.arrayProto) [] = some (buffer (some r.arrayProto) [])) <|
      seq (collect r i front.length [] rest) (array r.prior rest j)

theorem spread_iff : Pass (spread r i xs ys j) w a t b ↔
    TemporalMatrix.Split r i xs ys w j t ∧ b = a := by
  rw [spread,seq_iff]
  constructor
  · rintro ⟨m,l,begin,rest⟩
    obtain ⟨opened,rfl⟩ := start_iff.mp begin
    obtain ⟨u,d,pre,tail⟩ := seq_iff.mp rest
    obtain ⟨front,rfl⟩ := take_iff.mp pre
    obtain ⟨empty,part⟩ := before_iff.mp tail
    obtain ⟨z,h,reads,last⟩ := seq_iff.mp part
    obtain ⟨items,rfl⟩ := collect_iff.mp reads
    obtain ⟨made,eq⟩ := array_iff.mp last
    exact ⟨⟨m,u,z,opened,front,empty,items,made⟩,eq⟩
  · rintro ⟨⟨m,u,z,opened,front,empty,items,made⟩,eq⟩
    exact ⟨m,_,start_iff.mpr ⟨opened,rfl⟩,seq_iff.mpr ⟨u,_,take_iff.mpr ⟨front,rfl⟩,
      before_iff.mpr ⟨empty,seq_iff.mpr ⟨z,_,collect_iff.mpr ⟨items,rfl⟩,
        array_iff.mpr ⟨made,eq⟩⟩⟩⟩⟩

end JsProof.Test262.TemporalMatrixComposition
