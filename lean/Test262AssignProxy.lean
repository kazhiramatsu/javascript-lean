import Test262AssignProxyRealm

/-! The complete source proxy check uses the same Object.assign plans as
ordinary scripts. A callback exception is observed with its actual
post-state, and the compared key sequence is the trap's recorded log. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ProxyAssignments
open Objects Values

theorem record_one {h : Realm} {prior : List Key} (ready : h.extra.log = some prior) (k : Key) :
    (OwnTrap.record.run h k).1 = .normal .missing ∧
      (OwnTrap.record.run h k).2.extra.log = some (prior ++ [k]) := by
  simp only [OwnTrap.run,ready]
  exact ⟨trivial,rfl⟩

def Invoked (h : Realm) (a : Call) (usage : Use) (after : Realm) : Prop :=
  ∃ b target ready out, a.prepare h = some (b,target,ready) ∧
    Assign.Assigns (methods b) ready (.object target) [.object b.proxy] out ∧
    usage.consume out = some after

theorem invoke_iff (compare : Bool) (h : Realm) (a : Call) (usage : Use) (after : Realm) :
    step compare h (.invoke a usage) = some after ↔ Invoked h a usage after := by
  rw [step]
  cases hit : a.prepare h with
  | none =>
    refine ⟨fun bad => (by cases bad),?_⟩
    rintro ⟨_,_,_,_,ok,_⟩
    rw [hit] at ok
    cases ok
  | some prepared =>
    obtain ⟨b,target,ready⟩ := prepared
    change ((Assign.run (methods b) ready (.object target) [.object b.proxy]).bind
      (fun t => usage.consume t) = _) ↔ _
    rw [Assign.bind_some_iff]
    constructor
    · rintro ⟨out,ran,ok⟩
      exact ⟨_,_,_,_,hit,Assign.assigns_iff.mp ran,ok⟩
    · rintro ⟨_,_,_,out,yes,ran,ok⟩
      cases Option.some.inj (hit.symm.trans yes)
      exact ⟨_,Assign.assigns_iff.mpr ran,ok⟩

theorem Invoked.replayed {h after : Realm} {a : Call} {usage : Use}
    (ok : Invoked h a usage after) :
    ∃ b target ready out, a.prepare h = some (b,target,ready) ∧
      Assign.run (methods b) ready (.object target) [.object b.proxy] = some out ∧
      Assign.Replay (methods b) ready out.events out.heap ∧ usage.consume out = some after := by
  obtain ⟨b,target,ready,out,prepared,steps,used⟩ := ok
  exact ⟨_,_,_,_,prepared,Assign.assigns_iff.mpr steps,steps.replay,used⟩

def Performs (compare : Bool) (h : Realm) (s : Statement) (after : Realm) : Prop :=
  match s with
  | .invoke a usage => Invoked h a usage after
  | _ => simple compare h s = some after

theorem step_iff (compare : Bool) (h : Realm) (s : Statement) (after : Realm) :
    step compare h s = some after ↔ Performs compare h s after := by
  cases s with
  | invoke => exact invoke_iff _ _ _ _ _
  | _ => rfl

theorem Performs.observed {compare : Bool} {h after : Realm}
    (ok : Performs compare h .compare after) :
    h = after ∧ compare = true ∧ ∃ xs, h.extra.keys = some xs ∧ h.extra.log = some xs := by
  change simple _ _ _ = _ at ok
  rw [simple] at ok
  cases wanted : h.extra.keys with
  | none => rw [wanted] at ok; cases ok
  | some xs =>
    rw [wanted] at ok
    by_cases good : compare = true ∧ h.extra.log = some xs
    · simp only [ite_eq_left good] at ok
      cases ok
      exact ⟨rfl,good.1,xs,rfl,good.2⟩
    · simp only [ite_eq_right good] at ok
      cases ok

def execute (compare : Bool) (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: tail => (step compare h s).bind (fun next => execute compare next tail)

inductive Sequence (compare : Bool) : Realm → List Statement → Realm → Prop where
  | done : Sequence compare h [] h
  | next : Performs compare h s next → Sequence compare next tail after →
      Sequence compare h (s :: tail) after

theorem execute_iff (compare : Bool) (h : Realm) (ss : List Statement) (after : Realm) :
    execute compare h ss = some after ↔ Sequence compare h ss after := by
  induction ss generalizing h with
  | nil =>
    exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons s tail ih =>
    rw [execute,Objects.Assign.bind_some_iff]
    constructor
    · rintro ⟨state,first,rest⟩
      exact .next ((step_iff _ _ _ _).mp first) ((ih _).mp rest)
    · intro ran
      cases ran with
      | next first rest => exact ⟨_,(step_iff _ _ _ _).mpr first,(ih _).mpr rest⟩

theorem Sequence.deterministic {compare : Bool} {h final₁ final₂ : Realm} {ss : List Statement}
    (left : Sequence compare h ss final₁) (right : Sequence compare h ss final₂) : final₁ = final₂ :=
  Option.some.inj (((execute_iff _ _ _ _).mpr left).symm.trans ((execute_iff _ _ _ _).mpr right))

def Statement.invokes : Statement → Bool
  | .invoke .. => true
  | _ => false

def Statement.asserts : Statement → Bool
  | .checkCount .. | .identical | .absent .. | .compare | .invoke _ (.expect _) => true
  | _ => false

def Statement.compares : Statement → Bool
  | .compare => true
  | _ => false

def Selected (compare : Bool) (ss : List Statement) : Prop :=
  ss.any Statement.invokes = true ∧ ss.any Statement.asserts = true ∧ ss.any Statement.compares = compare

def Completes (compare : Bool) (ss : List Statement) : Prop :=
  Selected compare ss ∧ ∃ final, Sequence compare initial ss final

def check (compare : Bool) (ss : List Statement) : Bool :=
  ss.any Statement.invokes && ss.any Statement.asserts &&
    decide (ss.any Statement.compares = compare) && (execute compare initial ss).isSome

theorem completes_iff (compare : Bool) (ss : List Statement) :
    check compare ss = true ↔ Completes compare ss := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨call,test⟩,helper⟩,ok⟩
    cases result : execute compare initial ss with
    | none => rw [result] at ok; cases ok
    | some after => exact ⟨⟨call,test,helper⟩,_,(execute_iff _ _ _ _).mp result⟩
  · rintro ⟨⟨call,test,helper⟩,after,steps⟩
    rw [(execute_iff _ _ _ _).mpr steps]
    exact ⟨⟨⟨call,test⟩,helper⟩,rfl⟩

def Pass (compare strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Completes compare ss

theorem pass (compare : Bool) {src header body : String} {ts : Source.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check compare ss = true) (strict : Bool) :
    Pass compare strict (script strict src) :=
  ⟨ts,ss,lexedWith lexAll bind comment tokens strict,parsed,nonempty,
    (completes_iff compare ss).mp ok⟩

end JsProof.Test262.ProxyAssignments
