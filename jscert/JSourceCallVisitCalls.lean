import JSourceCallVisitReach

/-!
Direct invocations are separated from loop tests. Every declaration
number determines one site and each activation determines one number.
The actual call receiver is undefined in strict mode.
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

open Flow (Visits)

variable {event a b : Event}

theorem invocation (n : Nat) (q : Code) (s t : Flow.World) (x : Flow.Val)
    (id : Nat) (subject : Flow.Val) (vs : List Flow.Val) :
    Visits (Flow.expand (moduleFor q)) (program q x) s (.invoke id subject vs) t ↔
      ∃ event ∈ events n 0 x q, id = event.number+1 ∧ subject = .undef ∧
        vs = event.record.inputs ∧ t = s := by
  rw [all_requests q x n s (.invoke id subject vs) t]
  constructor
  · rintro ⟨event,mem,⟨eq,rfl⟩|⟨_,_,_,_,bad,_⟩⟩
    · obtain ⟨index,recv,actual⟩ := Flow.Request.invoke.inj eq
      exact ⟨event,mem,index,recv,actual,rfl⟩
    · cases bad
  · rintro ⟨event,mem,rfl,rfl,rfl,rfl⟩
    exact ⟨event,mem,.inl ⟨rfl,rfl⟩⟩

theorem Event.visited (mem : event ∈ events n 0 x q) (s : Flow.World) :
    Visits (Flow.expand (moduleFor q)) (program q x) s event.request s :=
  (invocation n _ _ _ _ _ _ _).mpr ⟨event,mem,rfl,rfl,rfl,rfl⟩

theorem fetch {k : Event → Nat} {log : List Event} (once : (log.map k).Nodup)
    (l : a ∈ log) (r : b ∈ log) (eq : k a = k b) : a = b := by
  induction log with
  | nil => cases l
  | cons e rest ih =>
    rw [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp l with rfl|ll <;> rcases List.mem_cons.mp r with rfl|rr
    · rfl
    · exact False.elim (once.1 (List.mem_map.mpr ⟨_,rr,eq.symm⟩))
    · exact False.elim (once.1 (List.mem_map.mpr ⟨_,ll,eq⟩))
    · exact ih once.2 ll rr

theorem by_number (l : a ∈ events n i x q) (r : b ∈ events n i x q)
    (eq : a.number = b.number) : a = b :=
  fetch (unique _ _ _ _) l r eq

theorem by_activation (l : a ∈ events n i x q) (r : b ∈ events n i x q)
    (eq : a.record.activation = b.record.activation) : a = b := by
  apply fetch (k := fun e => e.record.activation) _ l r eq
  have sorted := increasing n x q
  rw [← (projected x).1 _ n i,List.map_map] at sorted
  exact sorted.imp (fun h => by omega)

theorem from_number (q : Code) (n i : Nat) (x : Flow.Val) (index : Nat) :
    (∃ event ∈ events n i x q, event.number = index) ↔
      i ≤ index ∧ index < i + (terms q).length := by
  rw [← List.mem_range'_1,← ((numbers x).1 _ n _).mem_iff]
  exact List.mem_map.symm

theorem from_site (q : Code) (n i : Nat) (x : Flow.Val) (record : Site) :
    (∃ event ∈ events n i x q, event.record = record) ↔ record ∈ sites n x q := by
  rw [← (projected x).1 _ n i]
  exact List.mem_map.symm

theorem active_id (s : Flow.World) (q : Code) (x : Flow.Val) (id : Nat) :
    (∃ subject vs t, Visits (Flow.expand (moduleFor q)) (program q x) s (.invoke id subject vs) t) ↔
      1 ≤ id ∧ id ≤ (terms q).length := by
  constructor
  · rintro ⟨subject,vs,t,h⟩
    obtain ⟨a,mem,rfl,_⟩ := (invocation 0 _ _ _ _ _ _ _).mp h
    have bound := (from_number q 0 0 x _).mp ⟨a,mem,rfl⟩
    omega
  · rintro ⟨positive,small⟩
    obtain ⟨a,mem,number⟩ := (from_number q 0 0 x (id-1)).mpr (by omega)
    exact ⟨_,_,_,(invocation 0 _ _ _ _ _ _ _).mpr ⟨a,mem,by omega,rfl,rfl,rfl⟩⟩

end JsProof.JSCert.Source.CallVisit

#print axioms JsProof.JSCert.Source.CallVisit.invocation
#print axioms JsProof.JSCert.Source.CallVisit.Event.visited
#print axioms JsProof.JSCert.Source.CallVisit.fetch
#print axioms JsProof.JSCert.Source.CallVisit.by_number
#print axioms JsProof.JSCert.Source.CallVisit.by_activation
#print axioms JsProof.JSCert.Source.CallVisit.from_number
#print axioms JsProof.JSCert.Source.CallVisit.from_site
#print axioms JsProof.JSCert.Source.CallVisit.active_id
