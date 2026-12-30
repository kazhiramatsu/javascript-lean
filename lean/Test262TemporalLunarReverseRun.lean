import Test262TemporalLunarReverseCalls

/-!
Both method calls receive the same Duration object. The second one
uses the result of the first, and only the expectation may allocate a
third date from a separate argument. Earlier literals remain readable
throughout the sequence of table entries.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarReverse
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)
open TemporalDistance (Host)
open TemporalBoundary (Span NewSpan newSpan)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLunarDelta (Row table allowed room bag payload Built build Live family)
open TemporalLunarDelta (readAll allRead dateFields durationFields numeric)
open TemporalBoundary.Parser (method)
open TemporalLunarDelta (entries Present Bindings destructure ObjectEntries objectEntries)

variable {q : Program} {x : Row} {r : Host} {fn i : ObjectId} {xs : List Row}
  {S : Type} {w t : World S}

def checkRow (q : Program) (x : Row) :=
  room x && TagOrder.ordinary (copied q x) && test q x

def Comparison (strict : Bool) (r : Host) (fn : ObjectId) (q : Program)
    (x : Row) (w t : World S) :=
  ∃ a b c d i j k l u v y z endWorld,
    Result q x a b c d ∧
    TemporalBuiltin.Resolved strict w.heap r.root fn (.method "Duration" false "from") ∧
    NewSpan r.prior x.amount w i u ∧
    TemporalBuiltin.Resolved strict u.heap r.root r.factory q.params.factory ∧
    Argument r u (copied q x) v ∧ Built r v .date a j y ∧
    Operation strict r y j false ∧ Span r.prior x.amount y i ∧ Built r y .date b k z ∧
    Operation strict r z k true ∧ Span r.prior x.amount z i ∧ Built r z .date c l endWorld ∧
    Reference strict r q x a b d j endWorld t ∧ DateAt r t c l ∧ Span r.prior x.amount t i

theorem compare (strict : Bool) (live : Live r fn q.params w) (ok : checkRow q x) :
    ∃ t, Comparison strict r fn q x w t ∧ w.extendsHeap t := by
  rw [checkRow,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨a,b,c,d,done⟩ := calculated ok.2
  have good := done.forward.amount
  rw [Amount.allowed,Bool.and_eq_true] at good
  obtain ⟨i,u,span⟩ := newSpan r.prior w good.1
  obtain ⟨v,arg,uv⟩ := literal r u ok.1.2
  obtain ⟨j,y,start,vy⟩ := build (a:=a) (k:=.date) r v done.forward.input.projection.valid
  obtain ⟨k,z,ending,yz⟩ := build (a:=b) (k:=.date) r y done.forward.kept.projection.valid
  obtain ⟨l,e,actual,ze⟩ := build (a:=c) (k:=.date) r z done.backward.kept.projection.valid
  have host := live.keep span.kept
  have next := host.keep (World.append uv vy)
  have after := next.keep yz
  have state := (atDate start).keep (World.append yz ze)
  obtain ⟨t,expect,et⟩ := reference strict (after.keep ze) state done
  have first := span.span.keep (World.append uv vy)
  have both := first.keep yz
  have ut := World.append (World.append uv vy) (World.append yz (World.append ze et))
  exact ⟨t,⟨a,b,c,d,i,j,k,l,u,v,y,z,e,done,live.resolve strict,span,
    host.methods.before.fields.live.lookup strict,arg,start,lookup strict false next (atDate start),
    first,ending,lookup strict true after (atDate ending),both,actual,expect,
    (atDate actual).keep et,span.span.keep ut⟩,World.append span.kept ut⟩

inductive Visits (strict : Bool) (r : Host) (fn : ObjectId) (q : Program) :
    World S → List Row → ObjectId → World S → Prop where
  | done {w : World S} {i : ObjectId} : Visits strict r fn q w [] i w
  | next {w u t : World S} {x : Row} {xs : List Row} {i : ObjectId} :
    Bindings w.heap x i → Comparison strict r fn q x w u →
    Visits strict r fn q u xs (i+4) t → Visits strict r fn q w (x::xs) i t

theorem visit (strict : Bool) (live : Live r fn q.params w)
    (table : Present r w.heap xs i) (ok : xs.all (checkRow q)) :
    ∃ t, Visits strict r fn q w xs i t ∧ w.extendsHeap t := by
  induction xs generalizing w i with
  | nil => exact ⟨w,.done,World.unchanged w⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases table with
    | more head rest =>
      obtain ⟨u,step,kept⟩ := compare strict live ok.1
      have h := ok.1
      rw [checkRow,Bool.and_eq_true,Bool.and_eq_true] at h
      obtain ⟨t,tail,pres⟩ := ih (live.keep kept)
        (rest.keep fun j o node => (kept.2 j o node).1) ok.2
      exact ⟨t,.next (destructure head h.1.1) step tail,World.append kept pres⟩

def check (q : Program) :=
  allowed q.params.system && !q.rows.isEmpty && decide (q.rows.length ≤ Arrays.maxLength) &&
    TagOrder.ordinary (entries q.rows 0) && q.rows.all (checkRow q)

def Executed (strict : Bool) (r : Host) (fn : ObjectId) (q : Program) (w t : World S) :=
  ∃ u, ObjectEntries r q.rows w u ∧
    Visits strict r fn q u q.rows w.heap.nodes.length t ∧ w.extendsHeap t

def Verified (strict : Bool) (q : Program) :=
  allowed q.params.system = true ∧ q.rows.isEmpty = false ∧
  ∀ (S : Type) (r : Host) (fn : ObjectId) (w : World S),
    Live r fn q.params w → ∃ t, Executed strict r fn q w t

theorem verified (ok : check q) (strict : Bool) : Verified strict q := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1.1,ok.1.1.1.2,?_⟩
  intro S r fn w live
  obtain ⟨u,table⟩ := objectEntries r w ok.1.2 ok.1.1.2
  obtain ⟨t,steps,kept⟩ := visit (q := q) strict (live.keep table.kept) table.inner ok.2
  exact ⟨t,u,table,steps,World.append table.kept kept⟩

theorem realized {strict : Bool} (ok : Verified strict q) :
    ∃ r fn, ∃ w t : World Unit, Live r fn q.params w ∧ Executed strict r fn q w t := by
  have live := TemporalLunarDelta.Sample.live q.params
  obtain ⟨t,steps⟩ := ok.2.2 _ _ _ _ live
  exact ⟨_,_,_,t,live,steps⟩

end JsProof.Test262.TemporalLunarReverse
