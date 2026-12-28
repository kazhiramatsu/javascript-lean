import Test262TypedSetStore

/-!
Each prefix of the observed edit sequence has a concrete byte history.
All permitted encodings, including variable NaN payloads, support the same
indexed observations. Later writes can overwrite earlier writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetStore
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
inductive Applied (w : Witness) (le : Bool) (xs : Column) : Edits → History → Prop where
  | init : Writes w le 0 xs xs [] log → Readable w le xs log → Applied w le xs [] log
  | write {a : Edit} : Applied w le xs es prior → a.index < xs.length →
      Writes w le a.index [a.scalar] [a.value] prior log →
      Readable w le (image xs (a::es)) log → Applied w le xs (a::es) log

variable {w : Witness} {le : Bool} {xs : Column} {a : Edit} {es : Edits} {prior log : History}

theorem Applied.readable (done : Applied w le xs es log) :
    Readable w le (image xs es) log := by
  cases done with
  | init _ state | write _ _ _ state => exact state

theorem Applied.before (done : Applied w le xs (a::es) log) :
    ∃ old, Applied w le xs es old ∧ Writes w le a.index [a.scalar] [a.value] old log ∧
      ∀ pick, Admits pick log → Admits pick old := by
  cases done with
  | write prev _ changed _ =>
    exact ⟨_,prev,changed,fun _ accepted _ seen => accepted _ (changed.extends seen)⟩

theorem Applied.prefixes {future : Edits} (done : Applied w le xs (future ++ es) log) :
    ∃ old, Applied w le xs es old ∧ ∀ pick, Admits pick log → Admits pick old := by
  induction future generalizing log with
  | nil => exact ⟨_,done,fun _ ok => ok⟩
  | cons _ _ ih =>
    rw [List.cons_append] at done
    obtain ⟨_,earlier,_,back⟩ := done.before
    obtain ⟨_,initial,prior⟩ := ih earlier
    exact ⟨_,initial,fun _ ok => prior _ (back _ ok)⟩

theorem Readable.overwrite (previous : Readable w le xs prior)
    (fits : a.index < xs.length) (changed : Writes w le a.index [a.scalar] [a.value] prior log) :
    Readable w le (xs.set a.index a.value) log := by
  refine ⟨changed.valid previous.valid,?_,?_,?_⟩
  · rw [List.length_set];exact previous.small
  · rw [List.length_set];exact previous.size
  intro pick allowed i x hit
  by_cases eq : i = a.index
  · subst i
    rw [modified xs fits] at hit
    cases hit
    exact changed.read (j:=0) allowed rfl
  rw [retained xs eq] at hit
  have before : Admits pick prior := fun _ seen => allowed _ (changed.extends seen)
  exact (unrelated changed pick eq).trans (previous.all pick before i x hit)

theorem applyAll (w : Witness) (small : xs.length ≤ 10) (bound : w.length = some xs.length)
    (ok : check w.view.element xs es = true) (le : Bool) :
    ∃ log, Applied w le xs es log := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨initial,allowed⟩ := ok
  induction es with
  | nil =>
    obtain ⟨log,written⟩ := (TypedColumn.normalize_iff.mp initial).written (w:=w) le 0 []
    refine ⟨_,.init written ⟨written.valid (fun _ bad => by cases bad),small,bound,?_⟩⟩
    intro pick adm j v hit
    have read := written.read adm hit
    rw [Nat.zero_add] at read
    exact read
  | cons a es ih =>
    rw [List.all_cons,Bool.and_eq_true,Edit.check,Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq] at allowed
    obtain ⟨⟨fits,cast⟩,rest⟩ := allowed
    obtain ⟨old,before⟩ := ih rest
    have run : Normalized w.view.element [a.scalar] [a.value] :=
      .cons (TypedColumn.lane_iff.mp cast) .nil
    obtain ⟨_,write⟩ := run.written (w:=w) le a.index old
    have index : a.index < (image xs es).length := by rw [size];exact fits
    exact ⟨_,.write before fits write (before.readable.overwrite (a:=a) index write)⟩

structure Concrete (xs : Column) (es : Edits) (e : Element) (f : Factory) : Prop where
  allocated : TypedArraySetup.Built (TypedArraySetup.Request.via xs.length) e f
  methods : ∀ cap, TypedSetGate.Lookup (TypedStaticStore.layout xs.length e f) cap
  length : (record xs.length e f).length = some xs.length
  replay : ∀ le, ∃ log, Applied (record xs.length e f) le xs es log

theorem concrete {k : Family} {half : Bool} {flags : Features} {e : Element} {f : Factory}
    (ok : admitted k xs es = true) (seen : e ∈ k.elements half)
    (selected : f ∈ factories .mutable flags) : Concrete xs es e f := by
  obtain ⟨small,exactAll⟩ := each ok seen
  have bound := Nat.le_trans small (show 10 ≤ 4096 by decide)
  have len := TypedStaticStore.length bound e f
  exact ⟨TypedArraySetup.built (TypedStaticStore.sized e bound) selected,
    fun _ => TypedSetGate.lookup _ _,len,applyAll _ small len exactAll⟩
end JsProof.Test262.TypedSetStore
