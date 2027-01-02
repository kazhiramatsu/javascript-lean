import JModelArraySortCore
import JModelCallbackEvent
import Test262ArrayRatings

/-!
The exact rendered records and parsed reduction are coupled. The heap
produced by the stable sort feeds both the method lookup and the entire
callback traversal. Every row keeps its object identity. The observed
word is the reduction of those stable rows, including compact runs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SortRatings
open Test262 Test262.ArrayRatings
open Objects.ArraySort.Ratings (sortedRows gradeOf address)
open Objects.ArraySort.Dense (Filled Shape Framed)
open GeneratorMeta (num)
open Objects.Assign (lengthKey)
variable {rows : List ArrayRatings.Row} {call : Objects.Calls Unit} {h t : ArrayRatings.Memory}
  {c : ArrayRatings.Target} {bs : List ArrayRatings.Block}

def foldedTrail (rows : List ArrayRatings.Row) (c : ArrayRatings.Target) (h : ArrayRatings.Memory) :
    Objects.ArrayCallback.Trail Unit :=
  ⟨.normal (value c.word),h,events (reducer rows) c.compact [] 0 (sortedRows Row.grade rows)⟩

def LinkedRun (rows : List ArrayRatings.Row) (c : ArrayRatings.Target)
    (call : Objects.Calls Unit) (h : ArrayRatings.Memory) :=
  Objects.Get call (initial rows) 0 lengthKey (.object 0) 1 (.normal (num c.length),initial rows) ∧
  Objects.Get call (initial rows) 0 sortKey (.object 0) 2
    (.normal (.object (sortMethod rows)),initial rows) ∧
  SortPhases.OrderedRun
    (Objects.ArraySort.Dense.ops call (comparator rows) (gradeOf Row.grade rows)) (initial rows)
    (Objects.ArraySort.Dense.request 0 (comparator rows)) (.object 0) h rows.length ∧
  Filled h 0 0 ((sortedRows Row.grade rows).map address) ∧ Shape h 0 rows.length ∧
  Framed (initial rows) h 0 ∧ Members h rows ∧
  Objects.Get call h 0 foldKey (.object 0) 2 (.normal (.object (foldMethod rows)),h) ∧
  CallbackSegment.Whole (foldOps call (reducer rows) c.compact) h (foldRequest (reducer rows))
    (foldedTrail rows c h)

theorem linked_iff : LinkedRun rows c call h ↔ Executed rows c call h :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr SortPhases.ordered_iff
    (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => CallbackSegment.whole_iff)

theorem unique (left : LinkedRun rows c call h) (right : LinkedRun rows c call t) : h = t :=
  (Prod.mk.inj ((linked_iff.mp left).2.2.1.deterministic (linked_iff.mp right).2.2.1)).2

theorem count (bs : List ArrayRatings.Block) :
    (sortedRows Row.grade (expand bs)).length = (expand bs).length := by
  have len := (dense_sort bs).1.length
  rw [List.length_map,List.length_map,count_stamp] at len
  exact len

theorem word (ok : LinkedRun (expand bs) c call h) :
    c.word = reduce c.compact [] ((sortedRows Row.grade (expand bs)).map Prod.snd) := by
  obtain ⟨_,_,_,full,shape,_,members,_,ran⟩ := linked_iff.mp ok
  have expected := performed call (reducer (expand bs)) c.compact shape members
    (dense_sort bs).2.2 (count bs) full
  have result := congrArg Objects.ArrayCallback.Trail.result (ran.deterministic expected)
  exact Values.Datum.text.inj (Objects.Value.primitive.inj (Objects.Completion.normal.inj result))

theorem event_count {f compact s k ys} :
    (events f compact s k ys).length = ys.length := by
  induction ys generalizing s k with
  | nil => rfl
  | cons x xs ih => rw [events,List.length_cons,List.length_cons,ih]

theorem budget (ok : LinkedRun (expand bs) c call h) {cap} :
    (∃ actual, CallbackSegment.Bounded (foldOps call (reducer (expand bs)) c.compact) h
        (foldRequest (reducer (expand bs))) cap actual) ↔ (expand bs).length ≤ cap := by
  obtain ⟨_,_,_,_,_,_,_,_,run⟩ := ok
  rw [CallbackSegment.Whole.required run]
  change (events _ _ _ _ _).length ≤ cap ↔ _
  rw [event_count,count]

theorem occurrence {prefixEvents ev rest} (ok : LinkedRun rows c call h)
    (atEvent : (foldedTrail rows c h).events = prefixEvents ++ ev :: rest) :
    Nonempty (CallbackSegment.Site (foldOps call (reducer rows) c.compact) h
      (foldRequest (reducer rows)) (foldedTrail rows c h) prefixEvents ev rest) := by
  obtain ⟨_,_,_,_,_,_,_,_,run⟩ := ok
  exact run.at_event atEvent

def Seen (bs : List ArrayRatings.Block) (c : ArrayRatings.Target) :=
  let rows := expand bs
  (∀ r ∈ rows, 65 ≤ r.nameHead ∧ r.nameHead ≤ 90 ∧ ∀ u ∈ r.rest, 48 ≤ u ∧ u ≤ 57) ∧
  rows.length ≤ Objects.Arrays.maxLength ∧ rows.length = c.length ∧
  ∀ call, ∃ h, LinkedRun rows c call h ∧ (∀ t, LinkedRun rows c call t → t = h) ∧
    c.word = reduce c.compact [] ((sortedRows Row.grade rows).map Prod.snd)

theorem seen_iff : Seen bs c ↔ Passed bs c := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => ?_
  constructor
  · exact fun ⟨h,ok,_⟩ => ⟨h,linked_iff.mp ok⟩
  · rintro ⟨h,ok⟩
    have run := linked_iff.mpr ok
    exact ⟨h,run,fun _ other => unique other run,word run⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    Pass mode src ↔ ∃ header, ∃ source : ArrayRatings.Source,
      src = script mode (header ++ source.body) ∧ headerGrammar header = true ∧
      Flow.wp sys (decode lexAll parse source.tail) (fun c t => t = s ∧ Seen source.blocks c) s := by
  constructor
  · rintro ⟨header,source,ts,c,bind,comment,lex,parsed,ran⟩
    exact ⟨header,source,bind,(headerOK_eq _).symm.trans comment,c,s,
      decode_iff.mpr ⟨ts,lex,parsed,rfl⟩,rfl,seen_iff.mpr ran⟩
  · rintro ⟨header,source,bind,comment,c,_,run,_,seen⟩
    obtain ⟨ts,lex,parsed,_⟩ := decode_iff.mp run
    exact ⟨header,source,ts,c,bind,(headerOK_eq _).trans comment,lex,parsed,seen_iff.mp seen⟩

end JsProof.JSCert.Registered.SortRatings
