import Test262TemporalRowsBody

/-!
Array construction evaluates each duration binding before the first
callback. Every triple is stored in its own fresh array. Both the outer
indexed read and destructuring use real properties in the growing heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRows
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars OptionAt)
open TemporalBoundary (Host Live Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State seek storedDuration Scope)
open TemporalSeries (Row)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u : World S}
  {a b h : Calendars} {l : Loop} {x : Entry} {k : Key} {strict : Bool}

open TemporalTypes (Literal)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

def write (r : Host) (e : Env) (m : Mode) (x : Entry) (w : World S) (item : V) (t : World S) :=
  match m with
  | .each => ∃ i id, bound e x.amount (.object i) ∧
      Literal r.base w [.object i,x.row.number,x.row.text] id t ∧ item = Objects.Value.object id
  | .codes .. => item = x.row.text ∧ w = t

def project (e : Env) (m : Mode) (w : World S) (x : Entry) (item : V) :=
  match m with
  | .each =>
    ∃ i id, item = Objects.Value.object id ∧ bound e x.amount (.object i) ∧
      Reads w.heap id lengthKey (.primitive (.number (.ofNat 3))) ∧
      Reads w.heap id (indexKey 0) (.object i) ∧ Reads w.heap id (indexKey 1) x.row.number ∧
      Reads w.heap id (indexKey 2) x.row.text
  | .codes .. => item = x.row.text

theorem prepare (s : State r c st e w a) (ok : l.entries.all (l.good c st)) :
    TemporalRound.Prepare (S := S) (write r e l.mode) (project e l.mode) l.entries := by
  intro x mem start
  cases mode : l.mode with
  | codes => exact ⟨x.row.text,start,⟨rfl,rfl⟩,World.unchanged _,fun _ _ => rfl⟩
  | each =>
    have ready : l.ready st x := (Bool.and_eq_true_iff.mp (TemporalBoundary.each ok x mem)).1
    obtain ⟨i,d,read,_⟩ := resolved s mode ready
    have small : ([.object i,x.row.number,x.row.text] : List V).length ≤ Arrays.maxLength := by
      change 3 ≤ _
      decide
    obtain ⟨id,v,made,items,keep⟩ := TemporalTypes.literal r.base start small
    refine ⟨.object id,v,⟨i,id,read,made,rfl⟩,keep,?_⟩
    intro t later
    obtain ⟨len,get⟩ := items.2 _ later
    exact ⟨i,id,rfl,read,len,get 0 _ rfl,get 1 _ rfl,get 2 _ rfl⟩

theorem destructured {item : V} {i : ObjectId}
    (source : project e .each w x item) (read : bound e x.amount (.object i)) :
    ∃ id, item = Objects.Value.object id ∧ Reads w.heap id (indexKey 0) (.object i) ∧
      Reads w.heap id (indexKey 1) x.row.number ∧ Reads w.heap id (indexKey 2) x.row.text := by
  obtain ⟨j,id,eq,present,_,first,second,third⟩ := source
  have same : i = j := by
    unfold bound at read present
    rw [read] at present
    cases present
    rfl
  subst i
  exact ⟨id,eq,first,second,third⟩

end JsProof.Test262.TemporalRows
