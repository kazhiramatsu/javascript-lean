import Test262ThrowType

/-!
The first failed equality is reached after a complete valid prefix.
The ordinary helper and descriptor snapshots do not consult an
accessor value. The setter still receives its original RHS.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowType
open Values Objects

theorem Step.comparison {s c x y t} (ran : Step s c (.compared x y,t)) :
    s = t ∧ ∃ a b, (c = .same a b ∨ ∃ test, c = .whenReady test a b ∧
      s.ready test = some true) ∧ a.eval s = some x ∧ b.eval s = some y := by
  cases ran with
  | same seen =>
    obtain ⟨a,b,eq,left,right⟩ := seen
    cases eq
    exact ⟨rfl,_,_,.inl rfl,left,right⟩
  | whenReady enabled seen =>
    obtain ⟨a,b,eq,left,right⟩ := seen
    cases eq
    exact ⟨rfl,_,_,.inr ⟨_,rfl,enabled⟩,left,right⟩

theorem Ran.first {s cs out} (run : Ran s cs out) :
    ∀ {es x y t}, out = .failed es (.compared x y) t →
    ∃ prior c rest, cs = prior ++ c::rest ∧
      Ran s prior (.complete es t) ∧ Step t c (.compared x y,t) ∧ x ≠ y := by
  induction run with
  | done => intro es x y t eq; cases eq
  | @failed s c x y t cs checked diff =>
    intro es a b last eq
    cases eq
    obtain ⟨rfl,_⟩ := checked.comparison
    exact ⟨[],c,cs,rfl,.done,checked,diff⟩
  | @more s c t cs e out checked valid tail ih =>
    intro es x y last eq
    cases out with
    | complete => cases eq
    | failed prefixEvents evt u =>
      cases eq
      obtain ⟨prior,claim,rest,order,ran,bad,diff⟩ := ih rfl
      exact ⟨c::prior,claim,rest,congrArg (List.cons c) order,
        .more checked valid ran,bad,diff⟩

def position : Option Output → Option (Nat × V × V)
  | some (.failed es (.compared x y) _) => some (es.length,x,y)
  | _ => none

theorem at_position {s cs n x y} (hit : position (execute s cs) = some (n,x,y)) :
    ∃ prior c rest es t, cs = prior ++ c :: rest ∧ prior.length = n ∧
      Ran s prior (.complete es t) ∧ AllValid es ∧
      Step t c (.compared x y,t) ∧ x ≠ y := by
  cases run : execute s cs with
  | none => rw [run] at hit; cases hit
  | some out =>
    cases out with
    | complete => rw [run] at hit; cases hit
    | failed es e t =>
      rw [run] at hit
      cases e with
      | compared a b =>
        cases hit
        obtain ⟨prior,c,rest,order,ran,bad,diff⟩ := (execute_iff.mp run).first rfl
        exact ⟨prior,c,rest,es,t,order,ran.accounted.1.symm,ran,ran.accounted.2,bad,diff⟩
      | _ => cases hit

theorem receiver_read {h : Store} {o} {k : Name} (node : h.node proto = some o)
    (own : o.own k.key = some (pair (standard thrower) k)) :
    attempt h k none =
      some {h with extra := ⟨thrower,.object proto,[]⟩::h.extra} :=
  attempt_iff.mpr (.read (getter node own rfl))

theorem receiver_write {h : Store} {o} {k : Name} (node : h.node proto = some o)
    (own : o.own k.key = some (pair (standard thrower) k)) (v : V) :
    attempt h k (some v) =
      some {h with extra := ⟨thrower,.object proto,[v]⟩::h.extra} :=
  attempt_iff.mpr (.write (setter node own rfl v))

theorem hidden_and_restored (k : Name) :
    let h := initial (standard thrower)
    ¬ Test262.Properties.Enumerates h proto k.key ∧
    ∃ t, verify h k false true true = some t ∧ t.extra = [] ∧
      snapshot t k = snapshot h k ∧
      (∀ v, attempt t k (some v) =
        some {t with extra := [⟨thrower,.object proto,[v]⟩]}) ∧
      attempt t k none = some {t with extra := [⟨thrower,.object proto,[]⟩]} := by
  let h := initial (standard thrower)
  let o := addRestricted {prototype := some parent} (standard thrower)
  have node : h.node proto = some o := rfl
  have own : o.own k.key = some (restricted thrower thrower) :=
    installed _ _ _
  obtain ⟨t,ok,node',empty,own',_,_⟩ := restored node own rfl
  refine ⟨not_enumerated node own,t,ok,empty,(preserved node own rfl ok).1,?_,?_⟩
  · intro v
    rw [receiver_write node' own',empty]
    rfl
  · rw [receiver_read node' own',empty]
    rfl

-- A direct strict invocation uses this realm even when string
-- compilation is unavailable. It does not read the harness registry.
theorem unmapped_step {s : State} {x : String} (fresh : s.read x = none) :
    Step s (.unmapped x) (.collected (.object thrower),
      {s with env := (x,.intrinsic (.object thrower))::s.env}) := by
  apply Step.unmapped (callee_getter _)
  rw [State.bind,fresh]
  rfl

theorem split_position (helper strict available : Bool) (k l : Name) (side : Side)
    {x y z : String} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (tail : List Command) :
    position (execute (start splitLayout helper strict available)
      (.unmapped x :: .capture y k :: .capture z l ::
       .same (.binding x) (.field y side false) :: tail)) =
      some (3,.object thrower,.object (splitLayout k side)) := by
  let base := start splitLayout helper strict available
  let a : State := {base with env := [(x,.intrinsic (.object thrower))]}
  let b : State := {a with env := (y,.snapshot (pair splitLayout k))::a.env}
  let c : State := {b with env := (z,.snapshot (pair splitLayout l))::b.env}
  have first : Step base (.unmapped x) (.collected (.object thrower),a) := unmapped_step rfl
  have second : Step a (.capture y k) (.captured k (pair splitLayout k),b) := by
    apply Step.capture (initial_slots _ _)
    simp only [State.bind,State.read,a,lookupCell,ite_eq_right (Ne.symm xy)]
    rfl
  have third : Step b (.capture z l) (.captured l (pair splitLayout l),c) := by
    apply Step.capture (initial_slots _ _)
    simp only [State.bind,State.read,b,a,lookupCell,ite_eq_right (Ne.symm yz),ite_eq_right (Ne.symm xz)]
    rfl
  have compare : Step c (.same (.binding x) (.field y side false))
      (.compared (.object thrower) (.object (splitLayout k side)),c) := by
    refine Step.same ⟨_,_,rfl,?_,?_⟩
    · simp only [Term.eval,State.read,c,b,a,lookupCell,ite_eq_right xz,ite_eq_right xy]
      rfl
    · simp only [Term.eval,State.read,c,b,lookupCell,ite_eq_right yz]
      cases k <;> cases side <;> rfl
  have different : Objects.Value.object thrower ≠ .object (splitLayout k side) := by
    cases k <;> cases side <;> decide
  have failed := Ran.failed (cs := tail) compare different
  rw [execute_iff.mpr (.more first trivial (.more second trivial (.more third trivial failed)))]
  rfl
end JsProof.Test262.ThrowType
