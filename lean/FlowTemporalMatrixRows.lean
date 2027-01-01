import FlowTemporalMatrixMake

/-!
A row reads two source bindings in order. The calendar slots must
belong to those dates in the current heap. Build each list of duration
expectations before allocating the row and finally the test table.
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

open TemporalDay (bound)

def writeCase (r : Host) (c : Context) : Builder Case Case S :=
  fun x y => before (fun _ _ => y.item = x) (array r.prior (x.values c) y.id)

theorem writeCase_iff : Builds (writeCase r c) (fun _ => TemporalMatrix.WriteCase r c S) := by
  intro x y w a t b
  rw [writeCase,before_iff,array_iff]
  exact ⟨fun ⟨same,made,eq⟩ => ⟨⟨same,made⟩,eq⟩,fun ⟨⟨same,made⟩,eq⟩ => ⟨same,made,eq⟩⟩

def writeRow (r : Host) (c : Context) (e : Env) : Builder Row Slot S :=
  fun q y =>
    before (fun _ _ => y.item.row = q) <|
    before (fun _ _ => bound e q.first (.object y.item.left)) <|
    before (fun _ _ => bound e q.second (.object y.item.right)) <|
    before (fun w a => Shift.Valid c.p.system c.p.kind y.item.first ∧
      Shift.Valid c.p.system c.p.kind y.item.second ∧
      At r.host c.p y.item.first w a y.item.left ∧ At r.host c.p y.item.second w a y.item.right) <|
      seq (make (writeCase r c) q.units y.item.units) (array r.prior y.item.cells y.id)

theorem writeRow_iff {q : Row} {y : Entry Slot} :
    Pass (writeRow r c e q y) w a t b ↔ TemporalMatrix.WriteRow r c e a S q w y t ∧ b = a := by
  rw [writeRow,before_iff,before_iff,before_iff,before_iff,seq_iff]
  constructor
  · rintro ⟨same,left,right,⟨va,vb,src,dst⟩,m,l,rows,last⟩
    obtain ⟨items,rfl⟩ := (make_iff writeCase_iff).mp rows
    obtain ⟨made,eq⟩ := array_iff.mp last
    exact ⟨⟨same,left,right,⟨va,vb,src,dst⟩,m,items,made⟩,eq⟩
  · rintro ⟨⟨same,left,right,src,m,items,made⟩,eq⟩
    exact ⟨same,left,right,⟨src.first,src.second,src.left,src.right⟩,m,_,
      (make_iff writeCase_iff).mpr ⟨items,rfl⟩,array_iff.mpr ⟨made,eq⟩⟩

theorem builds : Builds (writeRow r c e) (fun a => TemporalMatrix.WriteRow r c e a S) :=
  fun _ _ _ _ _ _ => writeRow_iff

theorem table_iff {rows : List Row} {entries : List (Entry Slot)} :
    Pass (literal r (writeRow r c e) rows entries i) w a t b ↔
      TemporalMatrix.Literal r (TemporalMatrix.WriteRow r c e a S) rows w entries i t ∧ b = a :=
  literal_iff builds

end JsProof.Test262.TemporalMatrixComposition
