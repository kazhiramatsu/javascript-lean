import JModelProxyRemoveRoute

/-! Set up target attributes on the same heap, then read the updated
descriptor, length, and counter in the order selected by the script. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelete
open Objects (Heap ObjectId Key Outcome Descriptor)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num)
open Test262.ProxyForward (inert trapId targetId handlerId links)
open Test262.ProxyUpdate (Memory)
open Test262.ProxyRemove (Section Model Action Expect ops Removed accept)
open ProxyTransit (V Code named)
open ProxyCommit (Methods Models Stage stage Command expect EndpointAt)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {k : Key} {a : Action}
  {mode : Bool} {want : Expect} {xs ys : List Action}
open Objects.Assign (lengthKey)
open Objects.Integrity (ordinary)

def action (s : Section) (mode : Bool) : Action → Command Memory
  | .delete k want => expect (invocation s k) (accept mode want)
  | .define k d => expect (lift (fun h => ordinary.define h targetId k d))
      (fun b => decide (b = true))
  | .own k present => expect (lift (fun h => ordinary.own h targetId k))
      (fun d => decide (d.isSome = present))
  | .length n => expect (ProxyTransit.get inert lengthKey (.object targetId) targetId)
      (fun x => Test262.Properties.same x (num n))
  | .calls n => ProxyCommit.demand (fun h => decide (h.extra.calls = n))

theorem check {S A : Type} {h t : Heap S} {p : Code S A}
    {op : Flow.ObjectEffect.Operation S A} (ok : Flow.Effect.Implements machine p op) (test : A → Bool) :
    Runs machine (expect p test) h () t ↔
      (match op h with
      | some (.normal x,u) => if test x then some u else none
      | _ => none) = some t := by
  rw [ProxyCommit.expect_iff]
  constructor
  · rintro ⟨x,run,yes⟩
    rw [ok.mp (stage.mp run)]
    dsimp only
    rw [yes]
    rfl
  · intro yes
    cases e : op h <;> rw [e] at yes
    · cases yes
    · rename_i pair
      obtain ⟨c,u⟩ := pair
      cases c with
      | typeError | throwValue => cases yes
      | normal x =>
        dsimp only at yes
        cases b : test x <;> rw [b] at yes <;> cases yes
        exact ⟨_,stage.mpr (ok.mpr e),b⟩

theorem step_iff : Runs machine (action s mode a) h () t ↔
    Test262.ProxyRemove.Step s mode h a t := by
  unfold Test262.ProxyRemove.Step
  cases a with
  | delete k want =>
    rw [action,ProxyCommit.expect_iff]
    exact exists_congr fun b =>
      and_congr (stage.trans (removed b)) (enforced _ _ _ _)
  | define k d =>
    dsimp only
    rw [action,ProxyCommit.bool,atomic,Test262.ProxyRemove.check]
    cases ordinary.define h targetId k d with
    | none => exact ⟨fun a => (by cases a),fun a => (by cases a)⟩
    | some p =>
      rcases p with ⟨_|_|_,_⟩ <;> try exact ⟨fun a => (by cases a),fun a => (by cases a)⟩
      rename_i u b
      cases b <;> exact ⟨fun a => by cases a <;> rfl,fun a => by cases a <;> rfl⟩
  | own k present =>
    dsimp only
    rw [action,check (atomic _),Test262.ProxyRemove.check]
    cases ordinary.own h targetId k with
    | none => rfl
    | some p =>
      rcases p with ⟨_|_|_,_⟩ <;> try rfl
      dsimp only
      rename_i u d
      cases d.isSome <;> cases present <;> rfl
  | length n =>
    dsimp only
    rw [action,Test262.ProxyRemove.check]
    rw [check (ProxyTransit.get_iff inert lengthKey (.object targetId) targetId)]
    cases Objects.get inert h targetId lengthKey (.object targetId) h.nodes.length with
    | none => rfl
    | some p => rcases p with ⟨_|_|_,_⟩ <;> rfl
  | calls n =>
    dsimp only
    rw [action,ProxyCommit.demanded,decide_eq_true_iff,Test262.ProxyRemove.check]
    by_cases eq : h.extra.calls = n
    · rw [ite_eq_left eq,Option.some.injEq,and_iff_right eq]
    · rw [ite_eq_right eq]
      exact ⟨fun bad => (eq bad.1).elim,fun bad => (by cases bad)⟩

end JsProof.JSCert.Registered.ProxyDelete
