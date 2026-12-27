import Test262YieldSpreadBudget

/-!
Concrete descriptors, source preservation and the point of suspension. None of these laws depends on the Test262 fixtures.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

theorem snapshot_length {o i n xs} (ok : snapshot o i n = some xs) : xs.length = n := by
  induction n generalizing i xs with
  | zero => cases ok; rfl
  | succ n ih =>
    rw [snapshot] at ok
    obtain ⟨d,_,ok⟩ := unpack ok
    cases d with
    | accessor => cases ok
    | data =>
      obtain ⟨tail,hit,ok⟩ := unpack ok
      cases ok
      exact congrArg Nat.succ (ih hit)

theorem snapshot_index {o i n xs m v} (ok : snapshot o i n = some xs)
    (hit : Arguments.atIndex xs m = some v) :
    ∃ w e c, o.own (Assign.indexKey (i+m)) = some (.data v w e c) := by
  induction n generalizing i xs m with
  | zero => cases ok; cases hit
  | succ n ih =>
    rw [snapshot] at ok
    obtain ⟨d,found,ok⟩ := unpack ok
    cases d with
    | accessor => cases ok
    | data x w e c =>
      obtain ⟨tail,read,ok⟩ := unpack ok
      cases ok
      cases m with
      | zero => cases hit; exact ⟨w,e,c,found⟩
      | succ m =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact ih read hit

theorem dense_has_length {d j xs} (ok : Data.dense d j = some xs) :
    ∃ o w, d.heap.node j = some o ∧ Arrays.lengthOf o = some (xs.length,w) ∧
      ∀ m v, Arguments.atIndex xs m = some v →
        ∃ a b c, o.own (Assign.indexKey m) = some (.data v a b c) := by
  rw [Data.dense] at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨o,found,ok⟩ := unpack ok
  obtain ⟨⟨n,w⟩,length,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  refine ⟨o,w,found,?_,?_⟩
  · rw [snapshot_length ok]; exact length
  · intro m v hit
    have atCell := snapshot_index ok hit
    rw [Nat.zero_add] at atCell
    exact atCell

theorem committed {d i xs after} (ok : Data.commit d i xs = some after) :
    (∀ j, j ≠ i → after.heap.node j = d.heap.node j) ∧
      ∃ o, after.heap.node i = some o ∧ Arrays.lengthOf o = some (xs.length,true) ∧
        ∀ k, k < Arrays.maxLength →
          o.own (Assign.indexKey k) = (Arguments.atIndex xs k).map Descriptor.fresh := by
  rw [Data.commit] at ok
  obtain ⟨old,prior,ok⟩ := unpack ok
  obtain ⟨o,literal,ok⟩ := unpack ok
  cases ok
  refine ⟨fun _ ne => Heap.node_setNode_other d.heap ne o,o,
    Heap.node_setNode prior o,?_,?_⟩
  · have length := (Arrays.literal_length literal).1
    rw [List.length_map] at length
    exact length
  · intro k small
    rw [Arrays.literal_slot literal k small,Arguments.actual_slot]

theorem ArraySpread.fresh_copy {d i j after} (ok : ArraySpread d i (.object j) after) :
    i ≠ j ∧ after.heap.node j = d.heap.node j ∧
    ∃ xs o, d.dense j = some xs ∧ after.heap.node i = some o ∧
      Arrays.lengthOf o = some (xs.length,true) ∧
      ∀ k, k < Arrays.maxLength →
        o.own (Assign.indexKey k) = (Arguments.atIndex xs k).map Descriptor.fresh := by
  obtain ⟨src,xs,same,good,read,_,done⟩ := ok
  cases same
  rw [Bool.and_eq_true] at good
  have ne : i ≠ j := by
    intro eq
    cases eq
    have no := good.2
    change (!(Nat.beq i i)) = true at no
    rw [Nat.beq_refl] at no
    cases no
  obtain ⟨preserved,o,node,extent,atIndex⟩ := committed done
  exact ⟨ne,preserved _ (Ne.symm ne),xs,o,read,node,extent,atIndex⟩

theorem field_descriptor {d i k v t} (ok : Data.field d i k v = some t) :
    ∃ before after, d.heap.node i = some before ∧ t.heap.node i = some after ∧
      after.own (.string (units k)) = some (.fresh (.primitive v)) ∧
      ∀ q, q ≠ .string (units k) → after.own q = before.own q := by
  rw [Data.field] at ok
  obtain ⟨⟨result,h⟩,created,ok⟩ := unpack ok
  cases result with
  | typeError | throwValue => cases ok
  | normal b =>
    cases b with
    | false => cases ok
    | true =>
      cases ok
      obtain ⟨before,after,node,node',written,_,_,kept,_⟩ := (Copy.frame created).2.2
      exact ⟨before,after,node,node',written,kept⟩

theorem relay (lit : Literal) (d : Data) (v : V) (n : Nat) (task : Task) :
    resume lit d v (.waiting (n+1) task) = some (waiting d n task v) := rfl

theorem ignores_first (lit : Literal) (d : Data) (x y : V) :
    resume lit d x .start = resume lit d y .start := rfl

theorem done_stays_done (lit : Literal) (d : Data) (v : V) :
    resume lit d v .done = some (exhausted d) := rfl

theorem increment_once (amount count : Nat) (n : Nat) (task : Task) :
    Status.start.update count amount = count + amount ∧
    (Status.waiting n task).update count amount = count ∧
    Status.sent.update count amount = count ∧ Status.done.update count amount = count :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem fresh_reply (s : State) (r : StepResult) :
    r.segment.data.heap.node (s.record r).1 = none ∧
    (s.record r).2.data.heap.node (s.record r).1 =
      some (response r.segment.value r.segment.done) :=
  ⟨r.segment.data.heap.allocate_fresh (response r.segment.value r.segment.done),
    r.segment.data.heap.node_allocate (response r.segment.value r.segment.done)⟩

theorem outer_no_linebreak (ts : Tokens) (k : Kind) :
    Read.literal (⟨k,true⟩ :: ts) = none := by
  cases k <;> rfl

theorem separated_ellipsis (n : Nat) (line : Bool) (cs : List Char) :
    Lex.one n line '.' ('.' :: ' ' :: cs) = none := rfl
end JsProof.Test262.YieldSpread
