import ObjectKeyedInsertRules

/-!
The first match skips the callback even when the stored value is
undefined. Mutation is respected on both completion paths. A callback
that inserts the very key it received causes replacement in place,
without moving that key past other entries.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Insert
variable {S : Type} {ops : Methods S} {s t : S} {q : Request}
  {o : Owner} {i : ObjectId} {xs : Table} {k v : Value} {r : Response S}

variable {other : Response S} {old : Value} {ys : Table}

def Saves (ops : Methods S) :=
  ∀ s i b xs, ops.table (ops.save s i b xs) i = some (b,xs)

theorem Executes.unique (first : Executes ops s q r) (second : Executes ops s q other) :
    r = other := Option.some.inj ((run_iff.mpr first).symm.trans (run_iff.mpr second))

theorem Executes.rejection {why : Failure} (ok : Executes ops s q r)
    (reject : r.phase = .rejected why) : r.store = s ∧ r.result = .typeError := by
  cases ok with
  | receiver | weakKey | callback => exact ⟨rfl,rfl⟩
  | hit => cases reject
  | missing _ _ _ _ action =>
    cases action with
    | direct => cases reject
    | computed _ _ done => cases done <;> cases reject

theorem existing_key (ok : Executes ops s q r) (target : Target ops s q.owner q.receiver i xs)
    (key : acceptedKey ops s q = some k) (ready : usable ops s q = true)
    (found : lookup k xs = some v) : r = ⟨.hit,.normal v,s⟩ :=
  ok.unique (.hit target key ready found)

theorem direct_append (target : Target ops s q.owner q.receiver i xs)
    (key : acceptedKey ops s q = some k) (direct : q.op = .direct)
    (absent : lookup k xs = none) :
    Executes ops s q ⟨.direct,.normal q.argument,
      ops.save s i q.owner.kind (xs ++ [some ⟨k,q.argument⟩])⟩ := by
  rw [← append_fresh absent]
  exact .missing target key (by rw [usable,direct]) absent (.direct direct)

theorem stored {reg : Registered} {name : Owner}
    (ok : Valid reg name.kind xs) (allowed : keyFor reg name.kind q.key = some k) :
    Valid reg name.kind (write k v xs) := by
  exact ok.write ⟨key_fixed allowed,fun no => by cases name <;> cases no⟩

structure Called (ops : Methods S) (s : S) (q : Request) (i : ObjectId)
    (xs : Table) (k : Value) (result : Completion Value) (t : S) : Prop where
  target : Target ops s q.owner q.receiver i xs
  key : acceptedKey ops s q = some k
  ready : usable ops s q = true
  absent : lookup k xs = none
  computed : q.op = .computed
  called : ops.call s q.argument .undef [k] = some (result,t)

theorem Called.finish {result : Completion Value} (a : Called ops s q i xs k result t)
    (done : Finishes ops t q.owner i k result r) : Executes ops s q r :=
  .missing a.target a.key a.ready a.absent (.computed a.computed a.called done)

theorem Called.thrown (a : Called ops s q i xs k (.throwValue v) t) :
    run ops s q = some ⟨.abrupt,.throwValue v,t⟩ :=
  run_iff.mpr (a.finish .thrown)

theorem Called.typeError (a : Called ops s q i xs k .typeError t) :
    run ops s q = some ⟨.abrupt,.typeError,t⟩ :=
  run_iff.mpr (a.finish .typeError)

theorem Called.post_table (a : Called ops s q i xs k (.normal v) t)
    (current : ops.table t i = some (q.owner.kind,ys)) :
    Executes ops s q (commit ops t q.owner i ys k v
      (if (lookup k ys).isSome then .replace else .append)) := by
  cases hit : lookup k ys with
  | none => exact a.finish (.append current hit)
  | some old => exact a.finish (.replace current hit)

theorem Called.append (a : Called ops s q i xs k (.normal v) t)
    (current : ops.table t i = some (q.owner.kind,ys)) (absent : lookup k ys = none) :
    run ops s q = some ⟨.append,.normal v,ops.save t i q.owner.kind (ys ++ [some ⟨k,v⟩])⟩ := by
  rw [← append_fresh absent]
  exact run_iff.mpr (a.finish (.append current absent))

theorem Called.overwrite (a : Called ops s q i xs k (.normal v) t)
    (current : ops.table t i = some (q.owner.kind,ys)) (hit : lookup k ys = some old) :
    ∃ left right, lookup k left = none ∧ ys = left ++ some ⟨k,old⟩ :: right ∧
      run ops s q = some ⟨.replace,.normal v,
        ops.save t i q.owner.kind (left ++ some ⟨k,v⟩ :: right)⟩ := by
  obtain ⟨pre,post,first,before,write,_⟩ := existing hit v
  refine ⟨pre,post,first,before,?_⟩
  rw [← write]
  exact run_iff.mpr (a.finish (.replace current hit))

theorem Called.observed (a : Called ops s q i xs k (.normal v) t)
    (saves : Saves ops) (current : ops.table t i = some (q.owner.kind,ys))
    (ok : Executes ops s q r) :
    r.result = .normal v ∧ ∃ zs, ops.table r.store i = some (q.owner.kind,zs) ∧
      lookup k zs = some v ∧ ∀ j, j ≠ k → lookup j zs = lookup j ys := by
  rw [ok.unique (a.post_table current)]
  exact ⟨rfl,_,saves _ _ _ _,lookup_write _ _ _,fun _ ne => lookup_write_other ne _ _⟩

theorem zero_argument (a : Called ops s q i xs k result t)
    (strong : q.owner = .map) (negative : q.key = .primitive (.number .negZero)) :
    ops.call s q.argument .undef [.primitive (.number .posZero)] = some (result,t) := by
  have key := a.key
  rw [Insert.strong strong,negative,zeros.1] at key
  rw [Option.some.inj key]
  exact a.called

end Insert

end JsProof.Objects.Keyed
