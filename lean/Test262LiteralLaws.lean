import Test262LiteralExec

/-! The inherited descriptor can be installed only at an absent index.
A successful read path consists of ordinary Get derivations, each with
the object at that level as its original receiver. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.LiteralScripts
open Objects Values

theorem install_effect {o t : Object} {k : Key} {v : V}
    (ok : install o k v = some t) :
    ∃ index n w, k.arrayIndex = some index ∧ o.own k = none ∧
      Arrays.lengthOf o = some (n,w) ∧
      Arrays.lengthOf t = some (if Arrays.eligible n k then k.arrayIndex.getD 0 + 1 else n,w) ∧
      t.own k = some (.data v false false true) ∧
      ∀ q, q ≠ k → q ≠ Assign.lengthKey → t.own q = o.own q := by
  unfold install at ok
  cases idx : k.arrayIndex with
  | none => rw [idx] at ok; cases ok
  | some index =>
    rw [idx] at ok
    cases absent : o.own k with
    | some d => rw [absent] at ok; cases ok
    | none =>
      rw [absent] at ok
      cases old : Arrays.lengthOf o with
      | none => rw [old] at ok; cases ok
      | some pair =>
        obtain ⟨n,w⟩ := pair
        rw [old] at ok
        change (if (Arrays.writeElement o n w k v).1 then
          some ((Arrays.writeElement o n w k v).2.put k (.data v false false true))
          else none) = some t at ok
        cases write : Arrays.writeElement o n w k v with
        | mk did next =>
          rw [write] at ok
          cases did with
          | false => cases ok
          | true =>
            cases ok
            refine ⟨index,n,w,rfl,rfl,rfl,?_,Object.own_put _ _ _,?_⟩
            · have length := Arrays.write_length (Arrays.index_ne_length idx) old write
              rw [idx] at length
              rw [Arrays.lengthOf,Object.own_put_other _ (Ne.symm (Arrays.index_ne_length idx))]
              exact length
            · intro q other notLength
              rw [Object.own_put_other _ other]
              exact Arrays.write_frame other notLength write

inductive Chain : Realm → V → List Key → V → Realm → Prop where
  | stop : Chain h v [] v h
  | next : ArrayScripts.isArray h i = true →
      Get ArrayScripts.noCalls h i k (.object i) h.nodes.length (.normal v,t) →
      Chain t v tail x u → Chain h (.object i) (k :: tail) x u

theorem read_iff {h t : Realm} {i : ObjectId} {k : Key} {v : V} :
    ArrayScripts.read h i k = some (v,t) ↔
    Get ArrayScripts.noCalls h i k (.object i) h.nodes.length (.normal v,t) := by
  rw [get_iff,ArrayScripts.read]
  constructor
  · intro ok
    cases found : get ArrayScripts.noCalls h i k (.object i) h.nodes.length with
    | none => rw [found] at ok; cases ok
    | some pair =>
      obtain ⟨result,after⟩ := pair
      rw [found] at ok
      cases result <;> cases ok
      rfl
  · intro ok
    rw [ok]

theorem follow_iff (h : Realm) (v : V) (keys : List Key) (x : V) (final : Realm) :
    follow h v keys = some (x,final) ↔ Chain h v keys x final := by
  induction keys generalizing h v with
  | nil => exact ⟨fun eq => (by cases eq; exact .stop),fun ok => by cases ok; rfl⟩
  | cons k tail ih =>
    constructor
    · intro ok
      cases v with
      | object id =>
        rw [follow] at ok
        cases brand : ArrayScripts.isArray h id with
        | false => rw [brand] at ok; cases ok
        | true =>
          rw [brand] at ok
          change (ArrayScripts.read h id k).bind
            (fun (next,after) => follow after next tail) = some (x,final) at ok
          obtain ⟨⟨value,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
          exact .next brand (read_iff.mp read) ((ih _ _).mp rest)
      | _ => cases ok
    · intro chain
      cases chain with
      | next brand read rest =>
        rw [follow,brand,read_iff.mpr read]
        exact (ih _ _).mpr rest

theorem path_iff (h : Realm) (base : Base) (keys : List Key) (x : V) (t : Realm) :
    (Expression.path base keys).eval h = some (x,t) ↔
      ∃ v, base.eval h = some v ∧ Chain h v keys x t := by
  rw [Expression.eval,Assign.bind_some_iff]
  constructor
  · rintro ⟨v,start,done⟩
    exact ⟨v,start,(follow_iff _ _ _ _ _).mp done⟩
  · rintro ⟨v,start,done⟩
    exact ⟨v,start,(follow_iff _ _ _ _ _).mpr done⟩

end JsProof.Test262.LiteralScripts
