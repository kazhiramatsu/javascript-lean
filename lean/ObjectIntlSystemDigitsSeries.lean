import ObjectIntlSystemDigitsEntry
import ObjectIntlEntryPairs

/-!
Observable reads and the two iterations. The harness supplies an ordinary string table.
The loop is independent of hidden object ids and any calls into platform services.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SystemDigits
open Values (Text Number)
open Locales (text)

def row (r : Entry) : Text × Value := (r.key,text r.alphabet.source)

abbrev Payload := Bound.Data

def array (h : Heap Payload) (parent : ObjectId) (a : Alphabet) :=
  (Canonical.normal parent h a.values).2

def Samples (a : Alphabet) (h : Heap Payload) (i : ObjectId) (n : Nat) :=
  ∀ call, Get call h i (Assign.indexKey n) (.object i) 1
    (.normal (text (digit a n)),h)

structure Formatted {xs} (locale : Locale xs) (r : Entry) (h : Heap Payload)
    (p ctor fn : ObjectId) (legacy : Bool) (fallback : Bound.Fallback) : Prop where
  source : Strings.Iteration.Drains (.ready r.alphabet.source) r.alphabet.values
  allocated : Canonical.Created p h r.alphabet.values
  measured : ∀ call, Get call (array h p r.alphabet) h.nodes.length Assign.lengthKey
    (.object h.nodes.length) 1 (.normal (ArrayCallback.indexValue 10),array h p r.alphabet)
  resolved : Selected locale r.key
  calls :
    let (i,t) := Bound.create .number ctor (array h p r.alphabet)
    ∃ f u, t.node f = none ∧
      Bound.getter .number fn legacy fallback (.object i) t = (.normal (.object f),u) ∧
      u.extra.captures f = some (.number,i) ∧
      (∀ n ∈ indices, Step r.alphabet n ∧
        Bound.getter .number fn legacy fallback (.object i) u = (.normal (.object f),u) ∧
        Samples r.alphabet u h.nodes.length n ∧
        invoke locale r u i f (.ofNat n) = some (digit r.alphabet n) ∧
        invoke locale r u i f (.ofNat n) = expected r.alphabet n) ∧
      (Number.ofNat 10).le (.ofNat 9) = false

theorem formatted {xs} {locale : Locale xs} (plain : locale.Plain)
    {r : Entry} (mem : r ∈ table) (h : Heap Payload)
    (p ctor fn : ObjectId) (legacy : Bool) (fallback : Bound.Fallback) :
    Formatted locale r h p ctor fn legacy fallback := by
  have limit : r.alphabet.values.length ≤ Arrays.maxLength := by
    rw [units]; decide
  have created := Canonical.created p h limit
  refine ⟨spread _ (scalars (checked mem)),created,?_,selected locale mem,?_⟩
  · intro call
    have read := created.length call
    rw [units] at read
    exact read
  · let start := Bound.create .number ctor (array h p r.alphabet)
    have ready : start.2.extra.instances start.1 = some ⟨.number,none⟩ :=
      (Bound.created .number ctor (array h p r.alphabet)).2.2
    let saved := Bound.remember .number fn start.1 start.2
    have kept : saved.2.node h.nodes.length = some (Canonical.output p r.alphabet.values) :=
      Heap.allocate_preserves (Heap.allocate_preserves created.node {prototype:=some ctor})
        {prototype:=some fn}
    have later : saved.2.extra.instances start.1 = some ⟨.number,some saved.1⟩ :=
      (Bound.remembered .number fn start.1 start.2).2.2.1
    have capture : saved.2.extra.captures saved.1 = some (.number,start.1) :=
      (Bound.remembered .number fn start.1 start.2).2.2.2.1
    refine ⟨saved.1,saved.2,(Bound.remembered .number fn start.1 start.2).1,
      Bound.first ready _ _ _,capture,?_,stop⟩
    intro n inside
    have lt : n < r.alphabet.values.length := by rw [units]; exact Nat.lt_succ_of_le (bound inside)
    have seen := invoked plain mem capture n inside
    have access := (created.indexed n _ lt (slot _ _ inside)).1
    exact ⟨step _ _ inside,Bound.reused later _ _ _,fun _ => ⟨_,.own kept access,.data⟩,
      seen,seen.trans (same (checked mem) inside).symm⟩

def All {xs} (locale : Locale xs) (r : Entry) :=
  ∀ h p ctor fn legacy fallback, Formatted locale r h p ctor fn legacy fallback

inductive Series {xs} (locale : Locale xs) (h t : Heap Payload) :
    List Entry → List Value → Prop where
  | nil : Series locale h t [] []
  | cons {r rs i ids} :
      h.node i = none →
      BindPair.Destructured t i (text r.key) (text r.alphabet.source) →
      All locale r → Series locale h t rs ids →
      Series locale h t (r::rs) (.object i::ids)

theorem series {xs} {locale : Locale xs} (plain : locale.Plain)
    {h t : Heap Payload} {rs : List Entry} {ids : List Value}
    (each : ∀ r ∈ rs, r ∈ table) (linked : EntryPairs.Linked h t (rs.map row) ids) :
    Series locale h t rs ids := by
  induction rs generalizing ids with
  | nil => cases linked; exact .nil
  | cons r rs ih =>
    cases linked with
    | pair fresh loaded rest =>
      exact .cons fresh loaded (formatted plain (each r (.head _)))
        (ih (fun s mem => each s (.tail _ mem)) rest)

theorem entries {xs} {locale : Locale xs} (plain : locale.Plain)
    {h : Heap Payload} {i : ObjectId}
    (origin : EntryPairs.Origin h i (table.map row)) :
    ∃ t j ids, EntryPairs.Visit h t i (table.map row) j ids ∧ Series locale h t table ids := by
  obtain ⟨t,j,ids,visit⟩ := EntryPairs.visited origin
  exact ⟨_,_,_,visit,series plain (fun _ hit => hit) visit.pairs⟩

end JsProof.Objects.Intl.SystemDigits
