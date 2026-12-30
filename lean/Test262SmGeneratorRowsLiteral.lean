import Test262SmGeneratorRowsData

/-!
Outer array iteration drains through done. Inner destructuring takes just the requested width, then closes the iterator. Temporary result objects never escape the corresponding iterator projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRows
open Objects
open Values (Text Number)
open GeneratorMeta (V num Store key)
open Objects.Iteration.Indexed (Step plain Layout World Collected start read)
open Objects.IteratorResult (doneKey valueKey)

def layout : Layout := ⟨0,1⟩

-- The destructuring pattern consumes exactly its width. IteratorClose
-- follows the last non-done step. It does not request the final result.
inductive Take : World Unit → List V → World Unit → Prop where
  | stop : Take w [] w
  | more : Step (plain layout) w (i,t) →
      read t.heap i doneKey = some (.primitive (.flag false)) →
      read t.heap i valueKey = some v → Take t xs u → Take w (v::xs) u

theorem take_before_done {w xs t}
    (all : Collected (S:=Unit) (plain layout) w xs t) : ∃ u, Take w xs u := by
  induction all with
  | stop => exact ⟨_,.stop⟩
  | more step live val _ ih =>
    obtain ⟨u,rest⟩ := ih
    exact ⟨u,.more step live val rest⟩

-- Projection for the only potential close method. The four objects are
-- Object.prototype, Iterator.prototype, ArrayIteratorPrototype, iterator.
def returnRealm : Store := ⟨[{},{prototype := some 0},{prototype := some 1},{prototype := some 2}],()⟩

def call : Calls Unit := fun _ _ _ h => (.typeError,h)

def UnchangedClose :=
  Get call returnRealm 3 (key "return") (.object 3) 4 (.normal .undef,returnRealm)

theorem close : UnchangedClose := get_iff.mpr rfl

inductive Linked (h : Store) : List Row → List V → Prop where
  | nil : Linked h [] []
  | cons : h.node i = some (ArrayJoin.Dense.array id r.fields) →
      Linked h rs vs → Linked h (r::rs) (.object i::vs)

def Preserves (h t : Store) := ∀ i o, h.node i = some o → t.node i = some o

theorem Linked.keep {h rs vs t} (rows : Linked h rs vs) (ok : Preserves h t) :
    Linked t rs vs := by
  induction rows with
  | nil => exact .nil
  | cons node _ ih => exact .cons (ok _ _ node) ih

theorem Linked.size {h rs vs} (rows : Linked h rs vs) : vs.length = rs.length := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

inductive Allocated : Store → List Row → List V → Store → Prop where
  | nil : Allocated h [] [] h
  | next : h.allocate (ArrayJoin.Dense.array id r.fields) = (i,t) →
      Allocated t rs vs z → Allocated h (r::rs) (.object i::vs) z

theorem build (rs : List Row) (h : Store) :
    ∃ vs t, Allocated h rs vs t ∧ Linked t rs vs ∧ Preserves h t := by
  induction rs generalizing h with
  | nil => exact ⟨[],h,.nil,.nil,fun _ _ hit => hit⟩
  | cons r rs ih =>
    let o := ArrayJoin.Dense.array id r.fields
    obtain ⟨vs,t,placed,linked,preserve⟩ := ih (h.allocate o).2
    exact ⟨.object (h.allocate o).1::vs,t,.next rfl placed,
      .cons (preserve _ _ (h.node_allocate o)) linked,
      fun _ _ ok => preserve _ _ (Heap.allocate_preserves ok o)⟩

inductive Unpacked (h : Store) : List Row → List V → Prop where
  | nil : Unpacked h [] []
  | cons : Take (start h i .value) r.fields t →
      UnchangedClose → Unpacked h rs vs → Unpacked h (r::rs) (.object i::vs)

theorem unpack {h rs vs} (ok : Linked h rs vs) : Unpacked h rs vs := by
  induction ok with
  | nil => exact .nil
  | cons node _ ih =>
    obtain ⟨_,all,_⟩ := Iteration.Indexed.Literal.dense layout node (Row.bounded _)
    obtain ⟨_,steps⟩ := take_before_done all
    exact .cons steps close ih

-- Non-mutating projections of the inner and outer cursors onto the
-- original arrays. Object identities are the same in both projections.
def Matrix (source : Store) (rows : List Row) (vs : List V) :=
  ∃ h a t z, Allocated source rows vs h ∧
    h.allocate (ArrayJoin.Dense.array id vs) = (a,t) ∧ Linked t rows vs ∧
    Collected (plain layout) (start t a .value) vs z ∧
    z.cursor.source = none ∧ Unpacked t rows vs

theorem materialized {rows : List Row} (n : rows.length ≤ Arrays.maxLength) (source : Store) :
    ∃ vs, Matrix source rows vs := by
  obtain ⟨vs,h,alloc,linked,_⟩ := build rows source
  let o := ArrayJoin.Dense.array id vs
  have link := linked.keep (t:=(h.allocate o).2) (fun _ _ ok => Heap.allocate_preserves ok o)
  obtain ⟨z,all,_,done⟩ := Iteration.Indexed.Literal.dense layout
    (h.node_allocate o) (linked.size.symm ▸ n)
  exact ⟨vs,h,(h.allocate o).1,(h.allocate o).2,z,alloc,rfl,link,all,done,unpack link⟩

end JsProof.Test262.SmGeneratorRows
