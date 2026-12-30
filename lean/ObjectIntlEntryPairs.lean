import ObjectEnumerateRows
import ObjectIntlBindPair
import ObjectArrayDenseTrace

/-!
Project Object.entries on ordinary records to the complete dense callback schedule. Each pair is newly allocated. Destructuring advances its iterator twice then closes it, even though it did not ask for the terminal next result. Subsequent enumerations may start from any heap preserving the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.EntryPairs
open Enumerate (Fields Rows namesOf Visible create created create_small item)
open Values (Text)
variable {S : Type}

def factory : Arrays.Factory S := ⟨none,fun _ state => state⟩

def Preserves (h t : Heap S) := ∀ {i o}, h.node i = some o → t.node i = some o

inductive Linked (h t : Heap S) : Fields → List Value → Prop where
  | done : Linked h t [] []
  | pair : h.node i = none →
      BindPair.Destructured t i (.primitive (.text k)) v →
      Linked h t xs ids → Linked h t ((k,v)::xs) (.object i::ids)

structure Origin (h : Heap S) (i : ObjectId) (xs : Fields) : Prop where
  chain : BindPair.Chain h
  small : xs.length ≤ Arrays.maxLength
  table : ∃ o, h.node i = some o ∧ o.ownKeys = namesOf xs ∧ Visible o xs

structure Visit (h t : Heap S) (i : ObjectId) (xs : Fields) (j : ObjectId) (ids : List Value) : Prop where
  kept : Preserves h t
  fresh : h.node j = none
  created : ∃ u events, Rows factory i h xs ids u events ∧ create factory u ids = some (j,t) ∧
    ∀ call, Enumerate.Enumerates (Enumerate.ordinary factory call Assign.noBox) h
      (.enumerable .entries) (.object i)
      ⟨.normal j,t,.effect (.keys i (.normal (namesOf xs))) :: (events ++ [.array ids j])⟩
  pairs : Linked h t xs ids
  callbacks : ∀ (call : Calls S) (fn : ObjectId) (p : Value → Bool),
    (∀ id ∈ ids, p id = true) →
    ArrayCallback.Executes (ArrayCallback.Dense.ops call fn p) t
      (ArrayCallback.Dense.request j fn)
      ⟨.normal .undef,t,ArrayCallback.Dense.events j fn 0 ids⟩

variable {h t z : Heap S} {i : ObjectId} {xs : Fields} {ids : List Value}
  {events : List Enumerate.Event}

theorem Origin.later (start : Origin h i xs) (kept : Preserves h t) : Origin t i xs := by
  obtain ⟨chain,small,o,node,keys,visible⟩ := start
  exact ⟨⟨kept chain.root,kept chain.parentNode,kept chain.protoNode⟩,small,
    o,kept node,keys,visible⟩

theorem build (h : Heap S) (i : ObjectId) (xs : Fields) :
    ∃ ids t events, Rows factory i h xs ids t events := by
  induction xs generalizing h with
  | nil => exact ⟨[],h,[],.done⟩
  | cons entry rest ih =>
    obtain ⟨key,v⟩ := entry
    obtain ⟨a,t,hit⟩ := create_small factory h (vs:=item key v) (show 2 ≤ Arrays.maxLength by decide)
    obtain ⟨ids,z,events,more⟩ := ih t
    exact ⟨_,_,_,.next hit more⟩

theorem earlier {j : ObjectId} (kept : Preserves h t) (fresh : t.node j = none) :
    h.node j = none := by
  cases old : h.node j with
  | none => rfl
  | some o => have seen := kept old;rw [fresh] at seen;cases seen

theorem shape {vs : List Value} {j : ObjectId}
    (yes : create factory h vs = some (j,t)) (small : vs.length ≤ Arrays.maxLength) :
    t.node j = some (ArrayCallback.Dense.buffer none vs) := by
  obtain ⟨o,node,eq⟩ := (created yes).shape
  rw [Arrays.literal,List.length_map,ite_eq_left small] at eq
  cases eq
  exact node

theorem load (made : Rows factory i h xs ids t events)
    (chain : BindPair.Chain z) (keep : Preserves t z) : Linked h z xs ids := by
  induction made with
  | done => exact .done
  | @next h a u name x xs ids t events first rest ih =>
    have pair := keep (rest.kept (shape first (show 2 ≤ Arrays.maxLength by decide)))
    have more := ih keep
    have before : ∀ {xs ids}, Linked u z xs ids → Linked h z xs ids := by
      intro fields list linked
      induction linked with
      | done => exact .done
      | pair new loaded _ tail => exact .pair (earlier (created first).preserves new) loaded tail
    exact .pair (created first).fresh (BindPair.bind chain pair) (before more)

theorem visited (ready : Origin h i xs) : ∃ t j ids, Visit h t i xs j ids := by
  obtain ⟨o,node,keys,visible⟩ := ready.table
  obtain ⟨ids,t,events,made⟩ := build h i xs
  have small : ids.length ≤ Arrays.maxLength := made.length.symm ▸ ready.small
  obtain ⟨j,z,result⟩ := create_small factory t small
  have kept : Preserves h z := fun old => (created result).preserves (made.kept old)
  refine ⟨z,j,ids,kept,earlier (t:=t) (fun old => made.kept old) (created result).fresh,
    ⟨t,events,made,result,fun call => made.enumerated call node keys visible result⟩,
    load made (ready.later kept).chain (created result).preserves,?_⟩
  intro call fn p all
  exact ArrayCallback.Dense.executes call fn (shape result small) small
    ((Values.checked_all ..).mpr all)

end JsProof.Objects.Intl.EntryPairs
