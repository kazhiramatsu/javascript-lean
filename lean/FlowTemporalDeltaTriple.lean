import FlowTemporalDeltaAvailable
import FlowTemporalTypesSamples

/-!
Each table element is a triple of one unit and two independently
allocated arrays of expected fields. Construct both arrays before the
triple. Read them again by the actual references stored in that triple.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDeltaComposition
open Objects Objects.Temporal TemporalWorld TemporalDelta
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live Ready)
open TemporalRound (Point Held Created Args)
open TemporalConstruct (Literal)
open Values (Text)
open Rounding (Mode)
open Flow (Runs)
variable {S : Type} {w u v t z : World S} {r : TemporalInvalid.Realm}
  {strict since hours : Bool} {p : TemporalDelta.Program}
  {sys : Machine S} {i j k : ObjectId} {a b : Point}
  {m : Mode} {x : Text} {xs ys : List Literal} {d : Duration} {row : Row}

open TemporalTypesComposition (array array_iff array_keeps)
open TemporalRound (ValueBuilt ValueSeen)
open TemporalInvalidComposition (test_step)
variable {ref y h : V} {vs : List V}

def literal (r : TemporalInvalid.Realm) (vs : List V) : Code S V :=
  (array r vs).bind fun i => .done (.object i)

theorem literal_iff :
    Runs sys (literal r vs) w ref t ↔
      ∃ i, ref = .object i ∧ TemporalTypes.Literal r w vs i t := by
  rw [literal,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,made,out⟩
    cases out
    exact ⟨_,rfl,array_iff.mp made⟩
  · rintro ⟨_,rfl,made⟩
    exact ⟨_,_,array_iff.mpr made,.done⟩

def entry (r : TemporalInvalid.Realm) (row : Row) : Code S V :=
  (literal r (row.forward.map Literal.value)).bind fun left =>
    (literal r (row.backward.map Literal.value)).bind fun right =>
      literal r (triple row left right)

theorem make_entry_iff : Runs sys (entry r row) w ref t ↔ write r row w ref t := by
  rw [entry,Runs.bind_iff]
  constructor
  · rintro ⟨y,v,first,tail⟩
    obtain ⟨h,u,second,last⟩ := Runs.bind_iff.mp tail
    obtain ⟨k,eq,table⟩ := literal_iff.mp last
    exact ⟨y,v,h,u,k,literal_iff.mp first,literal_iff.mp second,table,eq⟩
  · rintro ⟨y,v,h,u,k,left,right,table,eq⟩
    exact ⟨y,v,literal_iff.mpr left,Runs.bind_iff.mpr
      ⟨h,u,literal_iff.mpr right,literal_iff.mpr ⟨k,eq,table⟩⟩⟩

theorem entry_keeps (made : write r row w ref t) : w.extendsHeap t := by
  obtain ⟨_,_,_,_,_,⟨_,_,a⟩,⟨_,_,b⟩,c,_⟩ := made
  exact World.append (array_keeps a) (World.append (array_keeps b) (array_keeps c))

def readFields (xs : List Literal) : V → Code S Unit
  | .object i => (contents i xs.length).bind fun actual =>
    ensure (decide (actual = xs.map Literal.value))
  | _ => .blocked "duration fields need a dense array"

theorem read_fields_iff :
    Runs sys (readFields xs ref) w () t ↔ ValueSeen w ref (.fields xs) ∧ w = t := by
  rw [ValueSeen]
  constructor
  · intro run
    cases ref <;> rw [readFields] at run <;> first | (solve | cases run) | skip
    obtain ⟨_,_,values,same⟩ := Runs.bind_iff.mp run
    obtain ⟨seen,rfl⟩ := contents_iff.mp values
    rw [ensure_iff,decide_eq_true_eq] at same
    obtain ⟨rfl,rfl⟩ := same
    exact ⟨⟨_,rfl,seen⟩,rfl⟩
  · rintro ⟨⟨_,rfl,items⟩,rfl⟩
    rw [readFields,Runs.bind_iff]
    exact ⟨_,_,contents_iff.mpr ⟨items,rfl⟩,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def inspectTriple (row : Row) : List V → Code S Unit
  | [x,left,right] =>
    seq (ensure (decide (x = .primitive (.text row.unit)))) <|
      seq (readFields row.forward left) (readFields row.backward right)
  | _ => .blocked "invalid difference entry"

theorem inspect_triple_iff :
    Runs sys (inspectTriple row vs) w () t ↔
      ∃ y h, vs = triple row y h ∧ ValueSeen w y (.fields row.forward) ∧
       ValueSeen w h (.fields row.backward) ∧ w = t := by
  constructor
  · intro run
    unfold inspectTriple at run
    split at run
    · rw [test_step,decide_eq_true_eq,seq_iff] at run
      obtain ⟨rfl,_,first,second⟩ := run
      obtain ⟨left,rfl⟩ := read_fields_iff.mp first
      exact ⟨_,_,rfl,left,read_fields_iff.mp second⟩
    · cases run
  · rintro ⟨y,h,rfl,left,right,rfl⟩
    rw [triple,inspectTriple,test_step,seq_iff]
    exact ⟨decide_eq_true rfl,_,read_fields_iff.mpr ⟨left,rfl⟩,read_fields_iff.mpr ⟨right,rfl⟩⟩

def checkEntry (row : Row) : V → Code S Unit
  | .object k => (contents k 3).bind (inspectTriple row)
  | _ => .blocked "expected a row reference"

theorem check_entry_iff :
    Runs sys (checkEntry row ref) w () t ↔ seen w row ref ∧ w = t := by
  constructor
  · intro run
    cases ref <;> rw [checkEntry] at run <;> first | (solve | cases run) | skip
    obtain ⟨_,_,read,inspect⟩ := Runs.bind_iff.mp run
    obtain ⟨visible,rfl⟩ := contents_iff.mp read
    obtain ⟨y,h,rfl,left,right,same⟩ := inspect_triple_iff.mp inspect
    exact ⟨⟨_,y,h,rfl,visible,left,right⟩,same⟩
  · rintro ⟨⟨_,y,h,rfl,visible,left,right⟩,rfl⟩
    rw [checkEntry,Runs.bind_iff]
    exact ⟨_,_,contents_iff.mpr ⟨visible,rfl⟩,inspect_triple_iff.mpr ⟨y,h,rfl,left,right,rfl⟩⟩

end JsProof.Test262.TemporalDeltaComposition
