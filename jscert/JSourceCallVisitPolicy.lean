import JSourceCallVisitProof

/-!
A caller can choose a permission relation over requests and worlds.
It suffices and is necessary to authorize each identified call and its
actual loop tests. Excluding even a discarded operand can prevent the
guarded derivation, while the underlying evaluation still terminates.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallVisit
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open CallTree
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
variable {q r : Code} {args more : List Code}
  {left right text : CallTree.Text} {sources : List CallTree.Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}
variable {id : Nat} {subject : Flow.Val} {vs : List Flow.Val} {op : Flow.Request}
  {jump : Bool} {cmd : Param.Command} {cmds : List Param.Command}

variable {allow : Flow.Permission} {reply : Flow.Reply}

def Allowed (allow : Flow.Permission) (s : Flow.World) (a : Event) :=
  allow a.request s ∧
    ∀ op t, Tests (localState s .undef) (GuardInput.actual a.record.inputs)
      a.record.source.cmds op t → allow op t

theorem policy (h : Evaluated cfg st cx n q x after) :
    Flow.Runs (Flow.system (moduleFor q) allow) (program q x) s reply t ↔
      reply = .ok (value x q) ∧ t = s ∧ ∀ event, Linked q n x after event → Allowed allow s event := by
  rw [Flow.Runs.policy_iff]
  change Flow.Runs (Pipeline.machine (terms q) false) _ _ _ _ ∧
    (∀ op u, Flow.Visits (Flow.expand (moduleFor q)) (program q x) s op u → allow op u) ↔ _
  rw [runs_iff]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,allowed⟩
    refine ⟨rfl,rfl,fun a link => ⟨allowed _ _ (link.reached _),?_⟩⟩
    exact fun _ _ test => allowed _ _ ((visits_iff h).mpr ⟨a,link,.inr test⟩)
  · rintro ⟨rfl,rfl,all⟩
    refine ⟨⟨rfl,rfl⟩,?_⟩
    intro op u visit
    obtain ⟨a,link,⟨rfl,rfl⟩|test⟩ := (visits_iff h).mp visit
    · exact (all a link).1
    · exact (all a link).2 _ _ test

def Authorized (cfg : Input) (st : St) (cx : Ctx) (e : E .t_expr)
    (n : Nat) (q : Code) (x : Flow.Val) (s : Flow.World)
    (allow : Flow.Permission) (reply : Flow.Reply) (t : Flow.World) :=
  ∃ post value, CallTree.Runs cfg st cx e post value ∧ reply = .ok value ∧ t = s ∧
    ∀ event, Linked q n x post event → Allowed allow s event

theorem authorized_iff (cfg : Input) (entry : Nested.Entry st cx n x)
    (parsed : CallTree.parse text = some q) (code : CallTree.compile text = some e)
    (allow : Flow.Permission) (s : Flow.World) (reply : Flow.Reply) (t : Flow.World) :
    Flow.Runs (Flow.system (moduleFor q) allow) (program q x) s reply t ↔
      Authorized cfg st cx e n q x s allow reply t := by
  constructor
  · intro run
    obtain ⟨post,seen⟩ := evaluate cfg entry (parse_iff.mp parsed).2
    rw [selected parsed code]
    exact ⟨post,_,seen.ran,(policy seen).mp run⟩
  · rintro ⟨post,result,ran,rfl,rfl,granted⟩
    obtain ⟨rfl,h⟩ := CallTree.outcome entry parsed code ran
    exact (policy h).mpr ⟨rfl,rfl,granted⟩

def deny (id : Nat) : Flow.Permission
  | .invoke target _ _, _ => id ≠ target
  | _, _ => True

theorem deny_iff (id : Nat) (q : Code) (x : Flow.Val) (s t : Flow.World) (reply : Flow.Reply) :
    Flow.Runs (Flow.system (moduleFor q) (deny id)) (program q x) s reply t ↔
      (id = 0 ∨ (terms q).length < id) ∧ reply = .ok (value x q) ∧ t = s := by
  constructor
  · intro run
    refine ⟨?_,(runs_iff q x false s t reply).mp run.erase⟩
    have inactive : ¬ (1 ≤ id ∧ id ≤ (terms q).length) := by
      intro active
      obtain ⟨_,_,_,seen⟩ := (active_id s q x id).mpr active
      exact (run.authorized _ _ seen) rfl
    omega
  · rintro ⟨off,rfl,same⟩
    subst t
    apply (execute q x s false).enforce (e := Flow.expand (moduleFor q)) (deny id)
    intro op u seen
    cases op with
    | invoke target r actual =>
      intro eq
      subst target
      have active := (active_id s q x id).mp ⟨_,_,_,seen⟩
      omega
    | _ => trivial

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.policy
#print axioms JsProof.JSCert.Source.CallVisit.authorized_iff
#print axioms JsProof.JSCert.Source.CallVisit.deny_iff
