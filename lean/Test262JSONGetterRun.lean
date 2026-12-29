import Test262JSONGetterEffect

/-! Keep both the earlier, committed delete and the installed own
accessor in the state carried by the exception. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONGetter
open Objects
open Values (Text)
open GeneratorMeta (V Store)

structure Program where
  source : Text
  target : Text
  deriving Repr, Lean.ToExpr

def result (p : Program) (root : V) (source : Store) : Outcome Phase V → Bool
  | (.throwValue (.object error),t) =>
    match t.extra with
    | .called i earlier =>
      decide (error+1 = t.nodes.length) && decide (root = .object i) &&
        (source.node i).any fun before =>
          (before.own (.string earlier)).isSome &&
          (before.own (.string p.target)).isSome &&
          (t.node i).any fun after =>
            (after.own (.string earlier)).isNone &&
            decide (after.own (.string p.target) =
              some (.accessor (some 2) none true true))
    | _ => false
  | _ => false

inductive Observed (p : Program) : V → Store → Outcome Phase V → Prop where
  | error {id : ObjectId} {source : Store} {t : Heap Phase}
      (called : t.extra = .called i earlier) (fresh : id+1 = t.nodes.length)
      (start : source.node i = some before)
      (had : (before.own (.string earlier)).isSome = true)
      (target : (before.own (.string p.target)).isSome = true)
      (finish : t.node i = some after)
      (deleted : after.own (.string earlier) = none)
      (accessor : after.own (.string p.target) = some (.accessor (some 2) none true true)) :
      Observed p (.object i) source (.throwValue (.object id),t)

theorem observed {p v h out} (ok : result p v h out = true) : Observed p v h out := by
  obtain ⟨c,t⟩ := out
  cases c with
  | normal | typeError => cases ok
  | throwValue err =>
    cases err with
    | primitive | symbol => cases ok
    | object id =>
      rw [result] at ok
      cases call : t.extra with
      | ready | installed => rw [call] at ok; cases ok
      | called i earlier =>
        rw [call] at ok
        obtain ⟨ids,start⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨fresh,root⟩ := Bool.and_eq_true_iff.mp ids
        cases of_decide_eq_true root
        cases pre : h.node i with
        | none => rw [pre] at start; cases start
        | some before =>
          rw [pre] at start
          obtain ⟨keys,finalHeap⟩ := Bool.and_eq_true_iff.mp start
          obtain ⟨had,target⟩ := Bool.and_eq_true_iff.mp keys
          cases post : t.node i with
          | none => rw [post] at finalHeap; cases finalHeap
          | some after =>
            rw [post] at finalHeap
            obtain ⟨gone,access⟩ := Bool.and_eq_true_iff.mp finalHeap
            exact .error call (of_decide_eq_true fresh) pre had target post
              (Option.isNone_iff_eq_none.mp gone) (of_decide_eq_true access)

def check (p : Program) :=
  JSONLive.run live p.source Phase.ready (world p.target) (result p)

def Verified (p : Program) :=
  JSONLive.Execution live p.source Phase.ready (world p.target)
    (fun v h out => JSONHeap.Created h ∧ Observed p v h out)

theorem verified {p} (ok : check p = true) : Verified p := by
  have run : JSONLive.Execution live p.source Phase.ready (world p.target) (Observed p) :=
    JSONLive.execution (fun h => JSONReviver.independent h getter (callback p.target h))
      observed ok
  obtain ⟨root,h,out,valid,actual,steps,obs⟩ := run
  exact ⟨root,h,out,valid,actual,steps,JSONLive.created prior actual,obs⟩

end JsProof.Test262.JSONGetter
