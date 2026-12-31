import ObjectBoundTransport

/-! Determinism, order and short-circuiting for metadata binding. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.BoundTransport
open BoundMetadata (lengthValue finish setInfo Named SetInfo)
open BoundProperties (nameKey lengthKey)
variable {S : Type} {ops : Ops S} {i n j : Nat} {h s t : Heap S}
  {out : Outcome S ObjectId} {error : Value}

theorem length_iff {r : Outcome S Value} :
    targetLength ops i h = some r ↔ OwnLength ops i h r := by
  apply Outcome.then_iff
  intro d u
  cases d with
  | none => exact ⟨fun e => (Option.some.inj e).symm,fun e => congrArg some e.symm⟩
  | some => exact Iff.rfl

theorem bind_iff : bind ops i n h = some out ↔ Bound ops i n h out := by
  unfold bind Bound
  apply Outcome.then_iff
  intro p state
  apply Outcome.after_iff (fun _ => length_iff)
  intro x u
  refine Assign.bind_some_iff.trans ?_
  exact exists_congr fun _ => and_congr BoundMetadata.set_iff
    (Outcome.then_iff fun _ _ => BoundMetadata.named_iff)

theorem determined {other} (a : Bound ops i n h out) (b : Bound ops i n h other) :
    out = other := Option.some.inj ((bind_iff.mpr a).symm.trans (bind_iff.mpr b))

theorem interrupted {p} (proto : ops.proto h i = some (.normal p,s))
    (raised : Proxies.own ops.proxy (s.allocate {prototype:=p}).2 i lengthKey =
      some (.throwValue error,t)) : bind ops i n h = some (.throwValue error,t) :=
  bind_iff.mpr (.normal proto (.thrown (.thrown raised)))

theorem missing (absent : Proxies.own ops.proxy h i lengthKey = some (.normal none,s)) :
    targetLength ops i h = some (.normal .undef,s) :=
  length_iff.mpr (.normal absent rfl)

theorem success (ok : Bound ops i n h (.normal j,t)) :
    ∃ p b x c a y d, ops.proto h i = some (.normal p,b) ∧ j = b.nodes.length ∧
      OwnLength ops i (b.allocate {prototype := p}).2 (.normal x,c) ∧
      SetInfo c j lengthKey (lengthValue n x) a ∧
      Proxies.get ops.proxy ops.call a i nameKey (.object i) = some (.normal y,d) ∧
      SetInfo d j nameKey (BoundMetadata.nameValue y) t := by
  cases ok with
  | normal proto reads =>
    cases reads with
    | normal got rest =>
      obtain ⟨u,installed,later⟩ := rest
      cases later with
      | normal name finished =>
        obtain ⟨_,_,set,eq⟩ := finished
        cases eq
        exact ⟨_,_,_,_,u,_,_,proto,rfl,got,installed,name,set⟩

end JsProof.Objects.BoundTransport
