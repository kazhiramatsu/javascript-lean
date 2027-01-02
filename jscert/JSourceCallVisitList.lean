import JSourceCallVisitPolicy

/-!
A finite list of requests for a chosen receiver, starting world and
address counter. Membership is exactly the operational visit relation.
Entries retain the site that issued a request, even when distinct sites
reach the same loop test with the same frame.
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

abbrev Point := Flow.Request × Flow.World

def probes (s : Flow.World) (x : Flow.Val) (jump : Bool) : List Point :=
  (Param.request jump false,Param.state s x) ::
    if Flow.truth x then [(Param.request jump false,Param.state s (Flow.flag false))] else []

def loops (s : Flow.World) : Flow.Val → List Param.Command → List Point
  | _, [] => []
  | _, .write bit :: rest => loops s (Flow.flag bit) rest
  | x, .reset jump :: rest => probes s x jump ++ loops s (Param.after x) rest

theorem probes_iff : (op,t) ∈ probes s x jump ↔ Test s x jump op t := by
  cases truth : Flow.truth x <;>
    simp [probes,truth,Test,Prod.mk.injEq,and_or_left]

theorem loops_iff : (op,t) ∈ loops s x cmds ↔ Tests s x cmds op t := by
  induction cmds generalizing x with
  | nil => exact iff_of_false (List.not_mem_nil) no_tests
  | cons cmd cmds ih =>
    rw [tests_cons]
    cases cmd with
    | write bit => simpa only [loops,Command,false_or,Param.value] using ih (x := Flow.flag bit)
    | reset jump =>
      rw [loops,List.mem_append,probes_iff,ih]
      rfl

def Event.points (a : Event) (s : Flow.World) : List Point :=
  (a.request,s) :: loops (localState s .undef) (GuardInput.actual a.record.inputs)
    a.record.source.cmds

theorem Event.points_iff (a : Event) : (op,t) ∈ a.points s ↔ a.hit s op t := by
  rw [Event.points,List.mem_cons,Prod.mk.injEq,loops_iff]
  rfl

structure Probe where
  owner : Event
  request : Flow.Request
  state : Flow.World

def candidates (q : Code) (n : Nat) (x : Flow.Val) (s : Flow.World) : List Probe :=
  (events n 0 x q).flatMap fun a => (a.points s).map fun pt => ⟨a,pt.1,pt.2⟩

theorem member {a : Probe} :
    a ∈ candidates q n x s ↔ a.owner ∈ events n 0 x q ∧ a.owner.hit s a.request a.state := by
  constructor
  · intro mem
    obtain ⟨event,index,point⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨req,u⟩,record,rfl⟩ := List.mem_map.mp point
    exact ⟨index,(event.points_iff).mp record⟩
  · rintro ⟨index,hit⟩
    exact List.mem_flatMap.mpr ⟨a.owner,index,List.mem_map.mpr
      ⟨(a.request,a.state),a.owner.points_iff.mpr hit,rfl⟩⟩

theorem candidates_iff (n : Nat) :
    Flow.Visits (Flow.expand (moduleFor q)) (program q x) s op t ↔
      ∃ a ∈ candidates q n x s, a.request = op ∧ a.state = t := by
  rw [all_requests q x n]
  constructor
  · rintro ⟨event,index,hit⟩
    exact ⟨⟨event,op,t⟩,member.mpr ⟨index,hit⟩,rfl,rfl⟩
  · rintro ⟨a,mem,rfl,rfl⟩
    exact ⟨a.owner,member.mp mem⟩

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.probes_iff
#print axioms JsProof.JSCert.Source.CallVisit.loops_iff
#print axioms JsProof.JSCert.Source.CallVisit.Event.points_iff
#print axioms JsProof.JSCert.Source.CallVisit.member
#print axioms JsProof.JSCert.Source.CallVisit.candidates_iff
