import FlowTemporalMonthGetter

/-!
The computed form must read the table that was bound by the script.
Evaluated by itself only requires some suitable table. Carry a link from the
named object through every heap extension. The simple form uses the actual
array returned by the pair's inner iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}


open Assign (indexKey)

def Link (p : TemporalMonth.Program) (row : Row) (tab : ObjectId)
    (ref : Option ObjectId) (w : World S) : Prop :=
  p.source = .computed → ∃ i o, ref = some i ∧ w.heap.node tab = some o ∧
    o.own (indexKey row.year) = some (.fresh (.object i))

theorem keep (link : Link p row tab ref w) (ext : w.extendsHeap t) :
    Link p row tab ref t := by
  intro source
  obtain ⟨i,o,id,node,own⟩ := link source
  exact ⟨i,o,id,(ext.2 _ _ node).1,own⟩

def limit (p : TemporalMonth.Program) (row : Row) (ref : Option ObjectId) : Code S Unit :=
  match p.limit,ref with
  | some _,_ => .done ()
  | none,some j => checkAt 1 j Assign.lengthKey (indexValue (p.stop row))
  | none,none => .blocked "no observed array length"

theorem limit_run (len : Length r p row w ref) : Trace (limit p row ref) w () w := by
  unfold limit
  cases fixed : p.limit with
  | some n => exact trace_iff.mpr .done
  | none =>
    obtain ⟨j,rfl,read⟩ := len.2 fixed
    exact trace_iff.mpr (checkAt_iff.mpr ⟨read,rfl⟩)

def expected (p : TemporalMonth.Program) (row : Row) (tab : ObjectId)
    (ref : Option ObjectId) (m : Nat) : Code S V :=
  match p.source with
  | .entries =>
    match ref with
    | some j => TemporalWorld.lookup 1 j (indexKey (m-1))
    | none => .blocked "no entries row"
  | .computed =>
    (TemporalWorld.objectAt tab (indexKey row.year)).bind fun j =>
      TemporalWorld.lookup 1 j (indexKey (m-1))
  | .condition d a b c => .done (indexValue (choice m row.year d a b c p.a.year))

theorem expected_run (link : Link p row tab ref w) (ev : Evaluated p row w m n ref) :
    Trace (expected p row tab ref m) w (indexValue n) w := by
  unfold expected
  cases ev with
  | simple src _ read =>
    rw [src]
    exact trace_iff.mpr (TemporalWorld.lookup_iff.mpr ⟨read,rfl⟩)
  | computed src _ _ read =>
    rw [src]
    obtain ⟨_,o,eq,node,own⟩ := link src
    cases eq
    exact bind_iff.mpr ⟨_,w,trace_iff.mpr (TemporalWorld.objectAt_iff.mpr
      ⟨fun _ => ⟨_,.own node own,.data⟩,rfl⟩),trace_iff.mpr
        (TemporalWorld.lookup_iff.mpr ⟨read,rfl⟩)⟩
  | selected src eq =>
    rw [src,← eq]
    exact trace_iff.mpr .done

end JsProof.Test262.TemporalMonthComposition
