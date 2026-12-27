import Test262IntrinsicVerifyFixture

/-!
The universal preconditions of the Script proof can be instantiated
together, including the two bindings needed to resolve a symbol key.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntrinsicOwn (reads Reads)

theorem resolved (x : Target) (s : Site) (separated : x.Separated) :
    x.Bound (layout x s) := by
  cases x with
  | path expr =>
    cases expr with
    | global _ => exact ⟨rfl,rfl⟩
    | field name k =>
      exact ⟨reads (o := link name 1 true) (w := true) (e := false) (c := true)
        rfl (Object.own_put _ _ _),rfl⟩
    | member name k =>
      exact ⟨.field (i := 1)
        (reads (o := link name 1 true) (w := true) (e := false) (c := true)
          rfl (Object.own_put _ _ _))
        (reads (o := link "prototype" 2 false) (w := false) (e := false) (c := false)
          rfl (Object.own_put _ _ _)),rfl⟩
  | symbolic name sym =>
    let src := Target.symbolic name sym
    have other : key "Symbol" ≠ key name := separated
    have binding : Reads (layout src s).heap 0 (key "Symbol") (.object 4) := by
      refine reads (o := top s src) (w := true) (e := false) (c := true) rfl ?_
      exact (Object.own_put_other _ other _).trans (Object.own_put _ _ _)
    refine ⟨.field (i := 1) ?_ ?_,0,.field (i := 4) binding ?_,rfl⟩
    · exact reads (o := top s src) (w := true) (e := false) (c := true)
        rfl (Object.own_put _ _ _)
    · exact reads (o := link "prototype" 2 false) (w := false) (e := false) (c := false)
        rfl (Object.own_put _ _ _)
    · exact reads (o := symbolNode src) (w := false) (e := false) (c := false)
        rfl (Object.own_put _ _ _)

theorem Approved.realized {p : Program} {s : Site} (ok : Approved p s) :
    Prepared (layout p.target s) p s :=
  ⟨resolved _ s (cohesive ok).1,primary_present p.target s,s.tag.tagged,
    placement p.target s (cohesive ok).2,entry_present p.target s⟩

theorem Program.Success.realized {p : Program} (ok : p.Success) (call : Calls Unit) :
    ∃ s t, Approved p s ∧ Observed (layout p.target s) p s ∧
      ProbedAt (layout p.target s) s call t ∧ Finished (layout p.target s) s t := by
  obtain ⟨s,approved,runs⟩ := ok
  obtain ⟨observed,t,probe,post,_⟩ := runs Unit _ call approved.realized
  exact ⟨s,t,approved,observed,probe,post⟩
end JsProof.Test262.IntrinsicVerify
