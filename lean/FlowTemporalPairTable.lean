import FlowTemporalPairRowImage

/-!
The entry list and outer table are computed from source rows. For
every reconstructed entry, retain its inner tables and both valid
source dates through all later allocations.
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

open TemporalDay (same)
open TemporalPair (Stored)
open TemporalMatrixComposition (make literal)
variable {st : Store} {rows : List Row}

def rowsImage (strict : Bool) (r : Host) (c : Context) (e : Env) (st : Store) :
    List Row → World S → Option (List (Entry Slot) × World S)
  | [],w => some ([],w)
  | q::qs,w => do
    let (y,u) ← rowImage strict r c e st q w
    let (ys,t) ← rowsImage strict r c e st qs u
    return (y::ys,t)

theorem rows_exact (strict : Bool) (ready : TemporalMove.State r.prior c st e w a)
    (ok : rows.all (Row.check c st)) :
    ∃ ys t, rowsImage strict r c e st rows w = some (ys,t) ∧
      Pass (make (writeRow r c e) rows ys) w a t a ∧ w.extendsHeap t ∧
      ys.length = rows.length ∧ ∀ y ∈ ys, Stored r c a y t := by
  induction rows generalizing w with
  | nil => exact ⟨[],w,rfl,skip_iff.mpr ⟨rfl,rfl⟩,World.unchanged _,rfl,
      fun _ h => nomatch h⟩
  | cons q qs ih =>
    obtain ⟨one,many⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨y,u,img,run,first,record⟩ := row_exact strict ready one
    obtain ⟨ys,t,result,tail,keep,size,stored⟩ := ih (ready.extend (same first _)) many
    refine ⟨y::ys,t,Assign.bind_some_iff.mpr ⟨_,img,Assign.bind_some_iff.mpr ⟨_,result,rfl⟩⟩,
      seq_iff.mpr ⟨_,_,run,tail⟩,World.append first keep,congrArg Nat.succ size,?_⟩
    intro z member
    cases member with
    | head => exact record.keep (same keep _)
    | tail _ h => exact stored _ h

def tableImage (strict : Bool) (r : Host) (c : Context) (e : Env) (st : Store)
    (rows : List Row) (w : World S) : Option (List (Entry Slot) × ObjectId × World S) := do
  let (ys,m) ← rowsImage strict r c e st rows w
  return (ys,m.heap.nodes.length,arrayValue r (ys.map Entry.cell) m)

theorem table_exact (strict : Bool) (ready : TemporalMove.State r.prior c st e w a)
    (ok : rows.all (Row.check c st)) (small : rows.length ≤ Arrays.maxLength) :
    ∃ ys i t, tableImage strict r c e st rows w = some (ys,i,t) ∧
      Pass (literal r (writeRow r c e) rows ys i) w a t a ∧ w.extendsHeap t ∧
      TemporalBoundary.Dense.Table r.prior t i (ys.map Entry.cell) ∧
      ∀ y ∈ ys, Stored r c a y t := by
  obtain ⟨ys,m,image,run,keep,size,records⟩ := rows_exact strict ready ok
  have fits : (ys.map Entry.cell).length ≤ Arrays.maxLength := by rw [List.length_map,size]; exact small
  have alloc := (canonical_array.mp (allocate r.prior m a fits)).1
  exact ⟨ys,m.heap.nodes.length,_,Assign.bind_some_iff.mpr ⟨_,image,rfl⟩,
    seq_iff.mpr ⟨_,_,run,array_iff.mpr ⟨alloc,rfl⟩⟩,World.append keep alloc.2.2,
    alloc.2.1,fun y h => (records y h).keep (same alloc.2.2 _)⟩

end JsProof.Test262.TemporalPairComposition
