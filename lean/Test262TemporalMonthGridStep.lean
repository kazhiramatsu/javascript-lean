import Test262TemporalMonthGridSelect

/-!
Link the number read at each index to the corresponding constructor argument, including the split between loop variables and fixed suffix arguments.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Realm Source Live Converted Obtained)
open TemporalWeekGrid (Home Extra Receiver)
open TemporalLex (Reader take word)
open GeneratorMeta (key V ascii)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalWeekGrid (Origin project projected)
open Projection (Scalar)
variable {S : Type} {w u t z : World S} {i j d k : ObjectId} {s : Site} {r : Realm}
  {e : Extra} {a : Row} {v y : Payload} {strict : Bool} {p : Program}

/-- Match each destructured number to its constructor argument position. -/
inductive Arguments (strict : Bool) : List String → List Nat → List V → List Literal → Prop where
  | done : Arguments strict [] [] [] []
  | more {id ids n ns vs ls} : Bound strict id (number n) →
      Arguments strict ids ns vs ls →
      Arguments strict (id::ids) (n::ns) (number n::vs) (.integer n::ls)

theorem arguments (strict : Bool) {names : List String} {xs : List Nat}
    (same : names.length = xs.length) :
    Arguments strict names xs (xs.map number) (xs.map fun x => Literal.integer (.ofNat x)) := by
  induction names generalizing xs with
  | nil => cases xs with
    | nil => exact .done
    | cons => cases same
  | cons _ _ ih => cases xs with
    | nil => cases same
    | cons => exact .more (bound _ _ _) (ih (Nat.succ.inj same))

def Linked (strict : Bool) (c : Cell) :=
  ∀ xs use args, c.row.shape = .fields xs use args →
    ∃ vs ls, c.row.data c.receiver = vs ++ [number c.row.expect] ∧
      c.row.source = .construct ⟨.dateTime,ls ++ args⟩ ∧
      Arguments strict c.row.inputs xs vs ls

theorem linked {c : Cell} (strict : Bool) (ok : Valid s c.row c.original c.actual) :
    Linked strict c := by
  intro xs use args eq
  refine ⟨_,_,?_,?_,arguments strict (ok.arity _ _ _ eq)⟩
  · rw [Row.data,eq]
    exact List.map_append
  · rw [Row.source,eq]; rfl

structure Step (strict : Bool) (r : Realm) (e : Extra) (s : Site) (c : Cell)
    (w t : World S) : Prop where
  destructure : Destructured w c
  data : Linked strict c
  value : Valid s c.row c.original c.actual
  expected : c.row.nested = true → Bound strict "expected" (number c.row.expect)
  numberValue : c.row.observation.expected.value = number c.row.expect
  run : ∃ i j, Selected strict r e s c w t i j ∧ Bound strict c.row.name (.object j)

theorem step {c : Cell} (strict : Bool) (home : Home r e s w) (ready : Ready r s w c) :
    ∃ t, Step strict r e s c w t ∧ w.extendsHeap t := by
  obtain ⟨t,i,j,h⟩ := select strict home ready
  exact ⟨t,⟨unpack ready,linked strict ready.valid,ready.valid,fun _ => bound _ _ _,
    rfl,⟨i,j,h,bound _ _ _⟩⟩,h.ext⟩

end JsProof.Test262.TemporalMonthGrid
