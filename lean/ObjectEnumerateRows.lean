import ObjectEnumeratePair

/-!
Object.entries on any finite sequence of enumerable string data
properties. The key snapshot is taken once. Each next read sees all
pair objects allocated so far. Pair allocation and list allocation
remain separate effects in the trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate
open Values

abbrev Fields := List (Text × Value)
def namesOf (xs : Fields) := xs.map (fun x => Key.string x.1)
def Visible (o : Object) (xs : Fields) :=
  ∀ x ∈ xs, o.own (.string x.1) = some (.fresh x.2)

variable {S : Type} {f : Arrays.Factory S} {i : ObjectId}

inductive Rows (f : Arrays.Factory S) (i : ObjectId) :
    Heap S → Fields → List Value → Heap S → List Event → Prop where
  | done : Rows f i h [] [] h []
  | next {h a u name x xs ids t events} :
      create f h (item name x) = some (a,u) →
      Rows f i u xs ids t events →
      Rows f i h ((name,x)::xs) (.object a::ids) t (entryEvents i a name x ++ events)

variable {h t z : Heap S} {o : Object} {xs : Fields} {ids : List Value}
  {events : List Event} {j : ObjectId}

theorem Rows.length (made : Rows f i h xs ids t events) :
    ids.length = xs.length := by
  induction made with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

theorem Rows.kept (made : Rows f i h xs ids t events) (node : h.node j = some o) :
    t.node j = some o := by
  induction made with
  | done => exact node
  | next hit _ ih => exact ih ((created hit).preserves node)

theorem Rows.collect (made : Rows f i h xs ids t events) (call : Calls S)
    (node : h.node i = some o) (visible : Visible o xs) (rev : List Value)
    (result : create f t (rev.reverse ++ ids) = some (j,z)) :
    runPhase (ordinary f call Assign.noBox) h (walk .entries i (namesOf xs) rev) =
      some ⟨.normal j,z,events ++ [.array (rev.reverse ++ ids) j]⟩ := by
  induction made generalizing rev with
  | done =>
    rw [List.append_nil] at result
    rw [List.append_nil]
    change (create f _ rev.reverse).map _ = _
    rw [result]
    rfl
  | @next h a u name x xs ids t events hit rest ih =>
    have more : Visible o xs := fun p hp => visible _ (List.mem_cons_of_mem _ hp)
    have read := visible (name,x) (List.mem_cons_self ..)
    have tail : create f t ((Value.object a :: rev).reverse ++ ids) = some (j,z) := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using result
    have step := ih ((created hit).preserves node) more _ tail
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at step
    change runPhase _ h (walk .entries i (Key.string name :: namesOf xs) rev) = _
    rw [entry call node read hit,step,List.append_assoc]
    rfl

theorem Rows.enumerated (made : Rows f i h xs ids t events) (call : Calls S)
    (node : h.node i = some o) (keys : o.ownKeys = namesOf xs) (visible : Visible o xs)
    (result : create f t ids = some (j,z)) :
    Enumerates (ordinary f call Assign.noBox) h (.enumerable .entries) (.object i)
      ⟨.normal j,z,.effect (.keys i (.normal (namesOf xs))) ::
        (events ++ [.array ids j])⟩ := by
  apply run_iff.mp
  rw [snapshot (ops:=ordinary f call Assign.noBox) (Assign.ordinary_keys node call Assign.noBox),
    keys,fromKeys,made.collect call node visible [] result]
  rfl

end JsProof.Objects.Enumerate
