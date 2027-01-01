import FlowTemporalMatrixStatement
import Test262TemporalPair

/-!
Insert the years sample, the months sample, and finally the array
containing the two dates and both sample identities. The outer table
is allocated only after these inner arrays have been populated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

abbrev Plan := TemporalDense.Program

open TemporalMatrixComposition (Builder Builds literal literal_iff)
open TemporalDay (bound)

def writeRow (r : Host) (c : Context) (e : Env) : Builder Row Slot S :=
  fun q y =>
    before (fun _ _ => y.item.row = q) <|
    before (fun _ _ => bound e q.first (.object y.item.left)) <|
    before (fun _ _ => bound e q.second (.object y.item.right)) <|
    before (fun w a => Shift.Valid c.p.system c.p.kind y.item.first ∧
      Shift.Valid c.p.system c.p.kind y.item.second ∧
      At r.host c.p y.item.first w a y.item.left ∧ At r.host c.p y.item.second w a y.item.right) <|
      seq (array r.prior (q.years.values c) y.item.yearsId) <|
      seq (array r.prior (q.months.values c) y.item.monthsId) (array r.prior y.item.values y.id)

theorem writeRow_iff {item : Entry Slot} :
    Pass (writeRow r c e q item) w a t b ↔ TemporalPair.Write r c e a S q w item t ∧ b = a := by
  rw [writeRow,before_iff,before_iff,before_iff,before_iff,seq_iff]
  constructor
  · rintro ⟨same,left,right,⟨va,vb,src,dst⟩,u,l,yrs,last⟩
    obtain ⟨one,rfl⟩ := array_iff.mp yrs
    obtain ⟨m,h,mos,final⟩ := seq_iff.mp last
    obtain ⟨two,rfl⟩ := array_iff.mp mos
    obtain ⟨three,eq⟩ := array_iff.mp final
    exact ⟨⟨same,left,right,⟨va,vb,src,dst⟩,u,m,one,two,three⟩,eq⟩
  · rintro ⟨⟨same,left,right,src,u,m,one,two,three⟩,eq⟩
    exact ⟨same,left,right,⟨src.first,src.second,src.left,src.right⟩,u,_,
      array_iff.mpr ⟨one,rfl⟩,seq_iff.mpr ⟨m,_,array_iff.mpr ⟨two,rfl⟩,array_iff.mpr ⟨three,eq⟩⟩⟩

theorem builds : Builds (writeRow r c e) (fun a => TemporalPair.Write r c e a S) :=
  fun _ _ _ _ _ _ => writeRow_iff

theorem table_iff {rows : List Row} {entries : List (Entry Slot)} :
    Pass (literal r (writeRow r c e) rows entries i) w a t b ↔
      TemporalMatrix.Literal r (TemporalPair.Write r c e a S) rows w entries i t ∧ b = a :=
  literal_iff builds

end JsProof.Test262.TemporalPairComposition
