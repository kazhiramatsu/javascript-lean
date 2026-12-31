import ObjectIntlTemporalEraPrefix
import ObjectIntlDatePlainArray
import ObjectIntlDateFractionBind

/-!
The for-of body reads type first. It only reads value on an era.
A successful match stops immediately and closes the ordinary iterator
through its inherited chain with no return method. No subsequent record
is read. Range source annotations are not involved in these operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalEra
open Values (Text)
open DatePlain (Entry record ids text)
open Options (field)
open Iteration.Indexed (Layout World Step read Collected plain)
open IteratorResult (doneKey valueKey)
open Assignment.Closing (Closed Hooks close_iff)

def answer (xs : List Entry) := xs.any eraFlag

def Shape (k : Kind) (xs : List Entry) :=
  if k.keep then ∃ tail, narrowEra tail ∈ xs
  else ∀ e ∈ xs, isEra e = false

theorem absent {xs : List Entry} (all : ∀ e ∈ xs, isEra e = false) : answer xs = false := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [answer,List.any_cons,eraFlag,all e (.head _)]
    exact ih (fun q hit => all q (.tail _ hit))

theorem hasEra {xs : List Entry} {tail} (hit : narrowEra tail ∈ xs) : answer xs = true := by
  induction xs with
  | nil => cases hit
  | cons e es ih =>
    rw [answer,List.any_cons]
    rcases List.mem_cons.mp hit with same|later
    · rw [← same,found];rfl
    · change (eraFlag e || answer es) = true
      rw [ih later,Bool.or_true]

theorem matched {k xs} (shape : Shape k xs) : answer xs = k.keep := by
  unfold Shape at shape
  split at shape
  next yes =>
    obtain ⟨_,hit⟩ := shape
    exact (hasEra hit).trans yes.symm
  next no => exact (absent shape).trans (Bool.eq_false_iff.mpr no).symm

structure Inspected (h : Heap Unit) (ref : Nat) (e : Entry) : Prop where
  kind : ∀ call, Get call h ref (field "type") (.object ref) 1
    (.normal (text e.key.text),h)
  value : isEra e = true → ∀ call, Get call h ref (field "value") (.object ref) 1
    (.normal (text e.text),h)
  matchTest : eraFlag e = true ↔ e.key.text = Options.ascii "era" ∧
    starts e.text (Options.ascii "A")

theorem inspected {h : Heap Unit} {i e} (live : h.node i = some (record e)) :
    Inspected h i e :=
  ⟨fun _ => ⟨_,.own live rfl,.data⟩,fun _ _ => ⟨_,.own live rfl,.data⟩,condition _⟩

def Returns (b : Bool) := ∀ hooks : Hooks Unit,
  Closed hooks DateFraction.iterator 0 (.normal b) (.normal b,DateFraction.iterator)

theorem ordinary (b : Bool) : Returns b := fun _ => close_iff.mp rfl

inductive Scan (layout : Layout) : World Unit → Nat → List Entry → Bool → Prop where
  | exhausted : Step (plain layout) w (j,t) →
      read t.heap j doneKey = some (.primitive (.flag true)) → Scan layout w ref [] false
  | early : Step (plain layout) w (j,t) →
      read t.heap j doneKey = some (.primitive (.flag false)) →
      read t.heap j valueKey = some (.object ref) → Inspected t.heap ref e →
      eraFlag e = true → Returns true → Scan layout w ref (e::tail) true
  | next : Step (plain layout) w (j,t) →
      read t.heap j doneKey = some (.primitive (.flag false)) →
      read t.heap j valueKey = some (.object ref) → Inspected t.heap ref e →
      eraFlag e = false → Scan layout t (ref+1) tail b → Scan layout w ref (e::tail) b

def Records (h : Heap Unit) (ref : Nat) (xs : List Entry) :=
  ∀ k e, ArrayJoin.item xs k = some e → h.node (ref+k) = some (record e)

theorem scan {layout : Layout} {w z : World Unit} {xs : List Entry} {n}
    (values : Collected (plain layout) w (ids n xs) z) (kind : w.cursor.kind = .value)
    (source : Records w.heap n xs) : Scan layout w n xs (answer xs) := by
  induction xs generalizing w n with
  | nil =>
    cases values with
    | stop step done => exact .exhausted step done
  | cons e es ih =>
    cases values with
    | more step done get rest =>
      obtain ⟨keep,live⟩ := Iteration.Indexed.Literal.passive_step step kind
      have checked := inspected (live _ _ (source 0 e rfl))
      rw [answer,List.any_cons]
      cases ok : eraFlag e with
      | true => exact .early step done get checked ok (ordinary true)
      | false =>
        refine .next step done get checked ok (ih rest keep ?_)
        intro k row hit
        rw [Nat.add_assoc,Nat.add_comm 1]
        exact live _ _ (source (k+1) row hit)

theorem complete {k xs} (shape : Shape k xs) (size : xs.length ≤ Arrays.maxLength)
    (layout : Layout) : Scan layout (Iteration.Indexed.start (DatePlain.heap xs) 0 .value)
      1 xs k.keep := by
  obtain ⟨z,values,_,_⟩ := (DatePlain.produced size).visits layout
  rw [←matched shape]
  refine scan values rfl ?_
  intro i e hit
  rw [Nat.add_comm]
  exact DatePlain.owned hit

end JsProof.Objects.Intl.TemporalEra
