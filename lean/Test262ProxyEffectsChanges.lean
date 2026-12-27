import Test262ProxyEffects

/-!
The trap counter and the newly non-extensible target survive TypeError.
The next successful delete on an absent key observes the updated world.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {s t : World} {op : Operation} {k q : Key} {d : Descriptor}

def locked (s : World) : World :=
  {s with target := {s.target with extensible := false}, count := s.count + 1}

def deleteTrap : Trap := ⟨.deleteProperty,.preventCount,.scalar (flag true)⟩

theorem room_check (room : s.count < 9007199254740991) :
    (guard (s.count < 9007199254740991) : Option Unit) = some () := by
  rw [guard,ite_eq_left room]
  rfl

theorem saw_prevention (room : s.count < 9007199254740991) :
    s.record .prevent = some (locked s) := by
  rw [World.record]
  exact repack (room_check room) rfl

theorem fired {reflect : Bool} (h : s.plan.trap = deleteTrap)
    (room : s.count < 9007199254740991) :
    Called s (.erase k reflect) (.scalar (flag true),locked s) := by
  apply Called.trap
  · rw [h]; rfl
  · rw [h]; exact saw_prevention room
  · rw [h]; rfl

theorem existing_key {reflect : Bool} (h : s.plan.trap = deleteTrap)
    (room : s.count < 9007199254740991) (present : s.target.own k = some d) :
    Invokes s (.erase k reflect) (.typeError,locked s) := by
  refine .after (fired h room) ?_
  have ok : Proxies.honorsOwn (locked s).target k none = false := by
    have hit : (locked s).target.own k = some d := present
    unfold Proxies.honorsOwn
    rw [hit]
    exact Bool.and_false _
  rw [validate,scalar,ok]
  rfl

theorem missing_key {reflect : Bool} (h : s.plan.trap = deleteTrap)
    (room : s.count < 9007199254740991) (missing : s.target.own k = none) :
    Invokes s (.erase k reflect) (truth true,locked s) := by
  refine .after (fired h room) ?_
  have ok : Proxies.honorsOwn (locked s).target k none = true := by
    have hit : (locked s).target.own k = none := missing
    unfold Proxies.honorsOwn
    rw [hit]
  rw [validate,scalar,ok]
  cases s.strict <;> cases reflect <;> rfl

theorem track_now {x} (reg : s.plan.register = .counter x) :
    Evaluates s .tracked (returned (num s.count),s) := by
  apply Evaluates.tracking
  rw [World.track,reg]

theorem delete_sequence {x} (reg : s.plan.register = .counter x)
    (h : s.plan.trap = deleteTrap) (first : s.count < 9007199254740991)
    (second : s.count + 1 < 9007199254740991) (present : s.target.own k = some d)
    (missing : s.target.own q = none) :
    Ran s [
      .observe (.invoke (.erase k true)) .typeError,
      .observe .tracked (.same (num (s.count + 1))),
      .observe (.invoke (.erase q true)) .truth,
      .observe .tracked (.same (num (s.count + 2)))]
      ([.typeError,.same (num (s.count + 1)),.truth,.same (num (s.count + 2))],locked (locked s)) := by
  have no := existing_key (reflect := true) h first present
  have yes := missing_key (s := locked s) (k := q) (reflect := true) h second missing
  exact .more (.observe (.invocation no) .typeError)
    (.more (.observe (track_now (s := locked s) reg) .same)
      (.more (.observe (.invocation yes) .truth)
        (.more (.observe (track_now (s := locked (locked s)) reg) .same) .done)))

theorem dispatch_preserves {v} (run : Invokes s op (v,t)) :
    t.strict = s.strict ∧ t.plan = s.plan ∧ t.saved = s.saved ∧ t.otherClosed = s.otherClosed := by
  cases run with
  | after ran _ =>
    cases ran with
    | trap _ applied _ =>
      cases editKind : s.plan.trap.before with
      | quiet | mark =>
        rw [editKind] at applied
        cases applied; exact ⟨rfl,rfl,rfl,rfl⟩
      | preventCount =>
        rw [editKind,Before.run,World.record] at applied
        obtain ⟨_,_,ok⟩ := unpack applied
        obtain ⟨_,_,ok⟩ := unpack ok
        cases ok; exact ⟨rfl,rfl,rfl,rfl⟩
      | defineCount =>
        rw [editKind,Before.run] at applied
        obtain ⟨_,_,applied⟩ := unpack applied
        rw [World.record] at applied
        obtain ⟨_,_,ok⟩ := unpack applied
        obtain ⟨_,_,ok⟩ := unpack ok
        cases ok; exact ⟨rfl,rfl,rfl,rfl⟩
end JsProof.Test262.ProxyEffects
