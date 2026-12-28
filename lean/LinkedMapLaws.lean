import LinkedMap

/-!
The forward direction covers every array length. Singletons suffice
for the converse, including the call-history obligation. An observed
return alone would be too weak for this equivalence.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Linked.DenseMap

inductive Matches (p : Program) (m : Mapping) :
    Nat → List Value → List Value → List Visit → Prop where
  | nil : Matches p m i [] [] []
  | item : interpret [x] m.post = some y → AllAllowed p tr →
      Matches p m (i+1) xs ys rest → Matches p m i (x::xs) (y::ys) (⟨i,x,tr⟩::rest)

/-- All dense arrays in the chosen element domain, including empty ones.
The claim mentions neither a witness sampler nor a step limit. -/
def Correct (p : Program) (m : Mapping) (f : Function) : Prop :=
  ∀ xs : List Value, xs.length < 2^32 → (∀ x ∈ xs, x.kind = m.kind) →
    ∃ ys events, Walk p f xs 0 xs (.normal ys) events ∧ Matches p m 0 xs ys events

variable {p : Program} {m : Mapping} {f : Function} {i : Nat}
  {xs ys : List Value} {events : List Visit} {tr : History} {x : Value}

theorem exactCount (h : Matches p m i xs ys events) :
    ys.length = xs.length ∧ events.length = xs.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | item _ _ _ ih => exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

private theorem traceAllowed (good : ∀ c ∈ tr, Allowed p c) : AllAllowed p tr := by
  induction tr with
  | nil => exact True.intro
  | cons _ _ ih =>
    exact ⟨good _ (.head _),ih (fun c h => good c (.tail _ h))⟩

theorem covered (ok : Valid p m.point) (r : Resolved p m f) (kind : x.kind = m.kind) :
    Admits f [x] := by
  have pre : Admits m.point [x] :=
    ⟨show [x.kind] = [m.kind] by rw [kind],rfl⟩
  have safe := (ok.2 [x] pre).1 _ (prefixCall r x) ⟨f.name,[x]⟩ (.head _)
  unfold Allowed at safe
  rw [r.name,r.lookupTarget] at safe
  exact safe

private theorem liftWalk (ok : Valid p m.point) (r : Resolved p m f)
    (whole : List Value) (typed : ∀ x ∈ xs, x.kind = m.kind) (i : Nat) :
    ∃ ys ev, Walk p f whole i xs (.normal ys) ev ∧ Matches p m i xs ys ev := by
  induction xs generalizing i with
  | nil => exact ⟨[],[],.nil,.nil⟩
  | cons v vs ih =>
    have kind := typed v (.head _)
    have pre : Admits m.point [v] :=
      ⟨show [v.kind] = [m.kind] by rw [kind],rfl⟩
    obtain ⟨safe,out,tr,expect,ran,_⟩ := ok.2 [v] pre
    change (interpret [v] m.post).map Completion.ret = some out at expect
    obtain ⟨result,e,h⟩ : ∃ y, interpret [v] m.post = some y ∧ .ret y = out := by
      cases value : interpret [v] m.post with
      | none => rw [value] at expect; cases expect
      | some y =>
        rw [value] at expect
        exact ⟨y,rfl,Option.some.inj expect⟩
    subst out
    obtain ⟨ys,ev,walk,post⟩ := ih (fun x mem => typed x (.tail _ mem)) (i+1)
    exact ⟨result::ys,⟨i,v,tr⟩::ev,
      .next (dispatch r _ _ _) (prefix_exec (prefixCall r v) ran) walk,
      .item e (traceAllowed (safe _ ran)) post⟩

theorem lift (r : Resolved p m f) (ok : Valid p m.point) : Correct p m f :=
  fun xs _ typed => liftWalk ok r xs typed 0

private theorem compose {s t u : State} (a : Path p s t) (b : Path p t u) : Path p s u := by
  induction a with
  | refl => exact b
  | more step _ ih => exact .more step (ih b)

theorem singleton (r : Resolved p m f) (ok : Correct p m f) (kind : x.kind = m.kind) :
    ∃ y history, expected m.point [x] = some (.ret y) ∧
      Exec p (start m.point [x]) (.ret y) history ∧ AllAllowed p history := by
  have typed : ∀ v ∈ [x], v.kind = m.kind := by
    intro v h; rw [List.mem_singleton.mp h]; exact kind
  obtain ⟨_,_,walk,post⟩ := ok [x] (show 1 < (2:Nat)^32 by decide) typed
  cases walk with
  | next env done tail =>
    cases tail
    cases post with
    | item expectedValue allowed _ =>
      rw [dispatch r] at env
      cases Option.some.inj env
      refine ⟨_,_,?_,compose (prefixCall r _) done,allowed⟩
      unfold expected
      change (interpret [x] m.post).map Completion.ret = _
      rw [expectedValue]
      rfl

private theorem unary {vs : Args} (typed : Typed m.point vs) :
    ∃ x, vs = [x] ∧ x.kind = m.kind := by
  change vs.map Value.kind = [m.kind] at typed
  cases vs with
  | nil => cases typed
  | cons v tail =>
    cases tail with
    | nil => exact ⟨v,rfl,(List.cons.inj typed).1⟩
    | cons => cases (List.cons.inj typed).2

theorem reflect (r : Resolved p m f) (ok : Correct p m f) : Valid p m.point := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · have : ∃ x : Value, x.kind = m.kind := by
      cases m.kind with
      | bigint => exact ⟨.big 0,rfl⟩
      | boolean => exact ⟨.boolean false,rfl⟩
    obtain ⟨v,h⟩ := this
    exact ⟨[v],show [v.kind] = [m.kind] by rw [h],rfl⟩
  · exact fun _ _ => ⟨true,rfl⟩
  · intro vs pre
    obtain ⟨v,rfl,h⟩ := unary pre.1
    obtain ⟨y,_,post,_⟩ := singleton r ok h
    exact ⟨.ret y,post⟩
  · intro vs pre
    obtain ⟨v,rfl,h⟩ := unary pre.1
    obtain ⟨y,hist,post,ran,allowed⟩ := singleton r ok h
    exact ⟨respect_prefixes ran allowed,.ret y,hist,post,ran,fun _ host w => reproduce ran host w⟩

theorem point_iff (r : Resolved p m f) : Valid p m.point ↔ Correct p m f :=
  ⟨lift r,reflect r⟩

end JsProof.Linked.DenseMap
