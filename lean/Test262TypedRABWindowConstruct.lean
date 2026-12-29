import Test262TypedRABWindowPlan

/-!
Native or subclass species reached through the inherited getter. In a
subarray call, the receiver may already be out of bounds. Reconstruct
the constructor arguments without reading the zeroed public byteOffset.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABWindow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Window (Method Span)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (atIndex concrete projected normalize emitted cells)
open IteratorStable (Module Action Part Grammar)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat name throwing)
open TypedSpeciesDefault (fresh)

open TypedArrays.Region (Input Constructed Fault Extent)
open TypedRABCallback (home selected source choose)
open TypedSpecies (resultId)
open TypedArrays.Species (Arguments Produced)

def target (r : Region) (e : Element) (b : Block) : Witness :=
  {r.record e b with id:=resultId}

def input (t : Region) (e : Element) (b : Block) : Input Unit :=
  ⟨e,0,false,fun h => (.ok (t.offset*e.bytes),h),
    t.count.map (fun n h => (.ok n,h)),fun _ => .live b.size⟩

def arguments (t : Region) (e : Element) : Arguments :=
  .region 0 (t.offset*e.bytes) t.count

theorem nativeArguments (a : Span) (r : Region) (e : Element) :
    a.arguments (r.view e) .subarray = arguments (sub r a) e := by
  change Arguments.region 0 (r.offset*e.bytes+a.first*e.bytes) a.fixed =
    .region 0 ((r.offset+a.first)*e.bytes) a.fixed
  rw [Nat.add_mul]

theorem aliases (a : Span) (r : Region) (e : Element) (b : Block) :
    a.alias (r.record e b) resultId = target (sub r a) e b := by
  unfold Span.alias Span.view Span.offset target Region.record Region.view sub
  dsimp only
  rw [Nat.add_mul]

variable {s : Buffer} {r t : Region} {e : Element} {le : Bool} {b : Block} {n : Nat}

theorem issued (image : Image e le s b) (ok : t.length s.size = some n) :
    Constructed (input t e b) resultId () (.ok (target t e b),()) := by
  have bound : t.endPos ≤ s.size := by
    unfold Region.length at ok
    split at ok
    · assumption
    · cases ok
  have bytes := Nat.mul_le_mul_right e.bytes bound
  rw [← image.size] at bytes
  refine .aligned (start:=t.offset*e.bytes) rfl (Nat.mul_mod_left _ _) ?_
  cases tags : t.count with
  | none =>
    have omitted : (input t e b).count = none := by rw [input];dsimp only;rw [tags];rfl
    refine .omitted omitted ?_
    have prod := TypedArrays.Region.Checked.success (p:=input t e b) (i:=resultId)
      (h:=()) (size:=b.size) rfl (Extent.auto (start:=t.offset*e.bytes) rfl
        (show t.offset*e.bytes ≤ b.size from by
          unfold Region.endPos at bytes;rw [tags] at bytes;exact bytes))
    unfold target Region.record Region.view
    rw [tags]
    exact prod
  | some m =>
    have present : (input t e b).count = some (fun h => (.ok m,h)) := by
      rw [input];dsimp only;rw [tags];rfl
    refine .supplied present rfl ?_
    unfold Region.endPos at bytes
    rw [tags,Nat.add_mul] at bytes
    have prod := TypedArrays.Region.Checked.success (p:=input t e b) (i:=resultId)
      (h:=()) (size:=b.size) rfl (Extent.explicit (start:=t.offset*e.bytes) (n:=m) bytes)
    unfold target Region.record Region.view
    rw [tags]
    exact prod

theorem outside (image : Image e le s b) (gone : t.length s.size = none) :
    ∃ why : Fault, why.error = .rangeError ∧
      Constructed (input t e b) resultId () (.error why,()) := by
  have tooLong : s.size < t.endPos := by
    unfold Region.length at gone
    split at gone
    · cases gone
    · exact Nat.lt_of_not_ge (by assumption)
  have bytes := Nat.mul_lt_mul_of_pos_right tooLong e.positive
  rw [← image.size] at bytes
  unfold Region.endPos at bytes
  cases tags : t.count with
  | none =>
    have omitted : (input t e b).count = none := by rw [input];dsimp only;rw [tags];rfl
    rw [tags] at bytes
    exact ⟨.offsetRange,rfl,.aligned rfl (Nat.mul_mod_left _ _) (.omitted omitted
      (.failed (size:=b.size) rfl (.outside (fun bad => by cases bad) bytes)))⟩
  | some m =>
    have present : (input t e b).count = some (fun h => (.ok m,h)) := by
      rw [input];dsimp only;rw [tags];rfl
    rw [tags,Nat.add_mul] at bytes
    exact ⟨.capacity,rfl,.aligned rfl (Nat.mul_mod_left _ _) (.supplied present rfl
      (.failed (size:=b.size) rfl (.excessive bytes)))⟩

def Shares (r : Region) (a : Span) (e : Element) (b : Block) (derived : Bool) :=
  let dst := target (sub r a) e b
  let args := a.arguments (r.view e) .subarray
  Produced (TypedSpeciesDefault.returned 2 args dst id)
    (source (r.record e b)) args (home derived) (.normal dst,selected derived)

theorem shares (image : Image e le s b) {a : Span}
    (size : (sub r a).length s.size = some a.count) (derived : Bool) :
    Shares r a e b derived := by
  have len : (target (sub r a) e b).length = some a.count :=
    (IteratorResize.measured image).trans size
  exact TypedSpeciesDefault.produced (src:=source (r.record e b))
    (args:=a.arguments (r.view e) .subarray) (dst:=target (sub r a) e b)
    (choose derived).1 ⟨⟨_,len,Nat.zero_le _⟩,rfl⟩ id
end JsProof.Test262.TypedRABWindow
