import ObjectIntlTagOrderLiteral

/-!
Object.entries reads each property on the current heap, allocates each
key/value pair, and finally allocates the array holding the resulting
references. The two indexed pair reads stay valid on the final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagOrder
open Values (Text)
open Enumerate (Rows Fields create Created created create_small entryEvents item Enumerates)
variable {S : Type} {f : Arrays.Factory S} {h u t : Heap S} {xs : Fields}
  {i j : ObjectId} {ids : List Value} {es : List Enumerate.Event}

def Read (h : Heap S) (i n : Nat) (v : Value) := ∀ call,
  Get call h i (Assign.indexKey n) (.object i) 1 (.normal v,h)

inductive Cells (h : Heap S) : Fields → List Value → Prop where
  | done : Cells h [] []
  | pair {xs : Fields} {j : Nat} {ids : List Value} : Read h j 0 (.primitive (.text k)) → Read h j 1 v →
      Cells h xs ids → Cells h ((k,v)::xs) (.object j::ids)

theorem pairs (f : Arrays.Factory S) (h : Heap S) (i : ObjectId) (xs : Fields) :
    ∃ u ids es, Rows f i h xs ids u es := by
  induction xs generalizing h with
  | nil => exact ⟨_,_,_,.done⟩
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    obtain ⟨a,z,hit⟩ := create_small f h (vs:=item k v) (by change 2 ≤ Arrays.maxLength;decide)
    obtain ⟨u,ids,es,more⟩ := ih z
    exact ⟨u,_,_,.next hit more⟩

theorem cells (build : Rows f i h xs ids u es) (done : create f u ids = some (j,t)) :
    Cells t xs ids := by
  have hold : ∀ {l o}, u.node l = some o → t.node l = some o := (created done).preserves
  clear done
  induction build with
  | done => exact .done
  | @next h a between key x xs ids u events hit more ih =>
    obtain ⟨left,atLeft,one⟩ := (created hit).index 0 (by decide)
    obtain ⟨right,atRight,two⟩ := (created hit).index 1 (by decide)
    exact .pair (fun _ => ⟨_,.own (hold (more.kept atLeft)) one,.data⟩)
      (fun _ => ⟨_,.own (hold (more.kept atRight)) two,.data⟩) (ih hold)

structure Listed (f : Arrays.Factory S) (h : Heap S) (i : ObjectId) (xs : Fields)
    (t : Heap S) (j : ObjectId) : Prop where
  phase : ∃ u ids es, Rows f i h xs ids u es ∧ Created f u ids j t ∧
    (∀ call, Enumerates (Enumerate.ordinary f call Assign.noBox) h (.enumerable .entries) (.object i)
      ⟨.normal j,t,.effect (.keys i (.normal (Enumerate.namesOf xs))) ::
        (es ++ [.array ids j])⟩) ∧
    ids.length = xs.length ∧ Cells t xs ids

def Entries (xs : Fields) : Prop :=
  ∀ {S} (f : Arrays.Factory S) (h : Heap S) p,
    ∃ t j, Listed f (h.allocate (table p xs)).2 h.nodes.length xs t j

theorem entries (named : TagOrder.ordinary xs = true) (size : xs.length ≤ Arrays.maxLength) :
    Entries xs := by
  intro S f h p
  let a := h.allocate (table p xs)
  obtain ⟨order,visible⟩ := keys p named
  obtain ⟨u,ids,es,build⟩ := pairs f a.2 h.nodes.length xs
  have bound : ids.length ≤ Arrays.maxLength := build.length.symm ▸ size
  obtain ⟨j,t,output⟩ := create_small f u bound
  exact ⟨t,j,⟨u,ids,es,build,created output,
    fun call => build.enumerated call (h.node_allocate _) order visible output,
    build.length,cells build output⟩⟩

end JsProof.Objects.Intl.TagOrder
