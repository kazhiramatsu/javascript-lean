import Test262AssignArrayRealm

/-! Execution and assertion contracts for direct array targets. A normal
comparison observes length and every element by SameValue. An invocation
retains the exact ordered internal-method trace, including failures. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayAssignments
open Objects Values

theorem same_iff (o : Object) (key : Key) (expected : Literal) :
    same o key expected = true ↔ read o key = some expected.value := by
  rw [same]
  cases read o key with
  | none => exact ⟨fun e => (by cases e),fun e => (by cases e)⟩
  | some v => exact (Properties.same_iff v expected.value).trans ⟨congrArg some,Option.some.inj⟩

def itemAt : List Literal → Nat → Option Literal
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i+1 => itemAt xs i

def Matches (o : Object) (n : Nat) (xs : List Literal) : Prop :=
  ∀ i v, itemAt xs i = some v → read o (Assign.indexKey (n+i)) = some v.value

theorem compareFrom_iff (o : Object) (n : Nat) (xs : List Literal) :
    compareFrom o n xs = true ↔ Matches o n xs := by
  induction xs generalizing n with
  | nil =>
    constructor
    · intro _ i v h; cases i <;> cases h
    · intro _; rfl
  | cons v vs ih =>
    rw [compareFrom,Bool.and_eq_true,same_iff,ih]
    constructor
    · rintro ⟨head,tail⟩ i x found
      cases i with
      | zero => cases found; exact head
      | succ j =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact tail j x found
    · intro all
      refine ⟨all 0 v rfl,?_⟩
      intro j x found
      rw [Nat.succ_add]
      exact all (j+1) x found

theorem compare_iff (o : Object) (xs : List Literal) :
    compare o xs = true ↔
      read o Assign.lengthKey = some (.primitive (.number (Number.ofNat xs.length))) ∧
      Matches o 0 xs := by
  rw [compare,Bool.and_eq_true,same_iff,compareFrom_iff]
  rfl

theorem observe_iff (h : Realm) (id : String) (ok : Object → Bool) (after : Realm) :
    observe h id ok = some after ↔
      h = after ∧ ∃ i o, named h id = some i ∧ isArray h i = true ∧
        h.node i = some o ∧ ok o = true := by
  constructor
  · intro checked
    rw [observe] at checked
    split at checked
    · cases checked
    · next found =>
      split at checked
      · next array =>
        split at checked
        · cases checked
        · next node =>
          split at checked
          · next answer =>
            cases checked
            exact ⟨rfl,_,_,found,array,node,answer⟩
          · cases checked
      · cases checked
  · rintro ⟨rfl,i,o,found,array,node,answer⟩
    rw [observe,found]
    dsimp only
    rw [ite_eq_left array,node]
    dsimp only
    exact ite_eq_left answer

def Invoked (h : Realm) (inputs : List Input) (usage : Use) (after : Realm) : Prop :=
  ∃ target sources ready out, prepare h inputs = some (target,sources,ready) ∧
    Assign.Assigns methods ready (.object target) sources out ∧ usage.consume out = some after

theorem invoke_iff (h : Realm) (inputs : List Input) (usage : Use) (after : Realm) :
    step h (.invoke inputs usage) = some after ↔ Invoked h inputs usage after := by
  rw [step]
  cases hit : prepare h inputs with
  | none =>
    refine ⟨fun bad => (by cases bad),?_⟩
    rintro ⟨_,_,_,_,ok,_⟩
    rw [hit] at ok
    cases ok
  | some prepared =>
    obtain ⟨target,sources,ready⟩ := prepared
    change ((Assign.run methods ready (.object target) sources).bind
      (fun t => usage.consume t) = _) ↔ _
    rw [Assign.bind_some_iff]
    constructor
    · rintro ⟨_,ran,ok⟩
      exact ⟨_,_,_,_,hit,Assign.assigns_iff.mp ran,ok⟩
    · rintro ⟨_,_,_,_,yes,ran,ok⟩
      cases Option.some.inj (hit.symm.trans yes)
      exact ⟨_,Assign.assigns_iff.mpr ran,ok⟩

theorem Invoked.replayed {h after : Realm} {inputs : List Input} {usage : Use}
    (ok : Invoked h inputs usage after) :
    ∃ target sources ready out, prepare h inputs = some (target,sources,ready) ∧
      Assign.run methods ready (.object target) sources = some out ∧
      Assign.Replay methods ready out.events out.heap ∧ usage.consume out = some after ∧
      ∀ v, out.result = .normal v → v = .object target := by
  obtain ⟨target,sources,ready,⟨result,heap,events⟩,prepared,steps,used⟩ := ok
  refine ⟨_,_,_,_,prepared,Assign.assigns_iff.mpr steps,steps.replay,used,?_⟩
  intro v success
  change result = .normal v at success
  subst result
  exact Assign.result_identity (Assign.assigns_iff.mpr steps)

def Performs (h : Realm) (s : Statement) (after : Realm) : Prop :=
  match s with
  | .invoke inputs usage => Invoked h inputs usage after
  | _ => simple h s = some after

theorem step_iff (h : Realm) (s : Statement) (after : Realm) :
    step h s = some after ↔ Performs h s after := by
  cases s with
  | invoke => exact invoke_iff _ _ _ _
  | _ => rfl

theorem Performs.compared {h after : Realm} {id : String} {xs : List Literal}
    (ok : Performs h (.compare id xs) after) :
    h = after ∧ ∃ i o, named h id = some i ∧ isArray h i = true ∧ h.node i = some o ∧
      read o Assign.lengthKey = some (.primitive (.number (Number.ofNat xs.length))) ∧
      Matches o 0 xs := by
  obtain ⟨eq,i,o,name,array,node,yes⟩ := (observe_iff h id (fun o => compare o xs) after).mp ok
  exact ⟨eq,i,o,name,array,node,(compare_iff _ _).mp yes⟩

def execute (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: tail => (step h s).bind (fun next => execute next tail)

inductive Sequence : Realm → List Statement → Realm → Prop where
  | done : Sequence h [] h
  | next : Performs h s next → Sequence next tail after → Sequence h (s :: tail) after

theorem execute_iff (h : Realm) (ss : List Statement) (after : Realm) :
    execute h ss = some after ↔ Sequence h ss after := by
  induction ss generalizing h with
  | nil =>
    exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons s tail ih =>
    rw [execute,Assign.bind_some_iff]
    constructor
    · rintro ⟨state,first,rest⟩
      exact .next ((step_iff _ _ _).mp first) ((ih _).mp rest)
    · intro ran
      cases ran with
      | next first rest => exact ⟨_,(step_iff _ _ _).mpr first,(ih _).mpr rest⟩

theorem Sequence.deterministic {h final₁ final₂ : Realm} {ss : List Statement}
    (left : Sequence h ss final₁) (right : Sequence h ss final₂) : final₁ = final₂ :=
  Option.some.inj (((execute_iff _ _ _).mpr left).symm.trans ((execute_iff _ _ _).mpr right))

def Statement.invokes : Statement → Bool
  | .invoke .. => true
  | _ => false

def Statement.asserts : Statement → Bool
  | .same .. | .identical | .compare .. | .invoke _ (.throws _) => true
  | _ => false

def Completes (ss : List Statement) : Prop :=
  ss.any Statement.invokes = true ∧ ss.any Statement.asserts = true ∧
    ∃ final, Sequence initial ss final

def check (ss : List Statement) : Bool :=
  ss.any Statement.invokes && ss.any Statement.asserts && (execute initial ss).isSome

theorem completes_iff (ss : List Statement) : check ss = true ↔ Completes ss := by
  simp only [check,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨call,test⟩,ok⟩
    cases result : execute initial ss with
    | none => rw [result] at ok; cases ok
    | some after => exact ⟨call,test,_,(execute_iff _ _ _).mp result⟩
  · rintro ⟨call,test,after,steps⟩
    rw [(execute_iff _ _ _).mpr steps]
    exact ⟨⟨call,test⟩,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, LexedWith lexAll strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧ Completes ss

theorem pass {src header body : String} {ts : Source.Tokens}
    {ss : List Statement} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,ss,lexedWith lexAll bind comment tokens strict,parsed,nonempty,(completes_iff ss).mp ok⟩

end JsProof.Test262.ArrayAssignments
