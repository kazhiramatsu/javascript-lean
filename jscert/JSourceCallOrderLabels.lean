import JSourceCallOrderLocate

/-!
Follow a concrete activation back to its exact operand path in the
tree and the original spelling at that call. This also recovers all
argument expressions whose values were submitted to the callee.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallOrder
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open CallTree
open CallVisit
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
variable {q r : Code} {args more : List Code}
  {left right text : CallTree.Text} {sources : List CallTree.Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}
variable {id : Nat} {subject : Flow.Val} {vs : List Flow.Val} {op : Flow.Request}
  {jump : Bool} {cmd : Param.Command} {cmds : List Param.Command}

variable {event : Event} {path : List Nat}

theorem event_positions (x : Flow.Val) :
    (∀ q n i, ∀ a ∈ events n i x q, ∃ j path args, a.number = i+j ∧
      (addresses q)[j]? = some path ∧
      atPath q path = some (.call a.record.source args) ∧ a.record.inputs = values x args) ∧
    (∀ args n i, ∀ a ∈ uses n i x args, ∃ j k path params, a.number = i+j ∧
      (childPaths args)[j]? = some (k,path) ∧
      (args[k]?.bind (fun q => atPath q path)) = some (.call a.record.source params) ∧
      a.record.inputs = values x params) := by
  refine mutual_induction (fun _ _ _ mem => by cases mem) ?_ (fun _ _ _ mem => by cases mem) ?_
  · intro p args ih n i a mem
    rw [events] at mem
    rcases List.mem_append.mp mem with inner|outer
    · obtain ⟨j,k,path,params,eq,hit,term,vals⟩ := ih _ _ _ inner
      exact ⟨j+1,k::path,params,by omega,
        by rw [addresses,List.getElem?_cons_succ,List.getElem?_map,hit]; rfl,
        by rw [call_path]; exact term,vals⟩
    · obtain rfl := List.mem_singleton.mp outer
      exact ⟨0,[],args,rfl,rfl,root_path _,rfl⟩
  · intro q args first rest n i a mem
    rw [uses] at mem
    rcases List.mem_append.mp mem with early|late
    · obtain ⟨j,path,params,eq,hit,term,vals⟩ := first _ _ _ early
      refine ⟨j,0,path,params,eq,?_,term,vals⟩
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      rw [childPaths,List.getElem?_append_left (by rw [List.length_map]; exact lt),List.getElem?_map,hit]
      rfl
    · obtain ⟨j,k,path,params,eq,hit,term,vals⟩ := rest _ _ _ late
      refine ⟨(terms q).length+j,k+1,path,params,by omega,?_,term,vals⟩
      rw [childPaths,List.getElem?_append_right (by rw [List.length_map,address_count.1]; omega),
        List.length_map,address_count.1,Nat.add_sub_cancel_left,List.getElem?_map,hit]
      rfl

theorem event_path (mem : event ∈ events n 0 x q) :
    ∃ path args, pathFor q (event.number+1) = some path ∧
      atPath q path = some (.call event.record.source args) ∧
      event.record.inputs = values x args := by
  obtain ⟨j,path,args,eq,hit,rest⟩ := (event_positions x).1 _ _ _ _ mem
  exact ⟨path,args,by rw [pathFor,eq,Nat.zero_add]; exact hit,rest⟩

theorem text_event_path (parsed : CallTree.parse text = some q)
    (mem : event ∈ events n 0 x q) :
    ∃ path args, pathFor text (event.number+1) = some path ∧
      atPath text path = some (.call event.record.source.text (spellings args)) ∧
      event.record.inputs = values x args := by
  obtain ⟨path,args,hit,term,vals⟩ := event_path mem
  refine ⟨path,args,by rw [text_pathFor parsed]; exact hit,?_,vals⟩
  rw [(parse_iff.mp parsed).1,raw_at,term]
  rfl

theorem path_event (n : Nat) (x : Flow.Val) (hit : pathFor q i = some path) :
    ∃ a ∈ events n 0 x q, a.number+1 = i := by
  cases i with
  | zero => cases hit
  | succ i =>
    rw [pathFor,List.getElem?_eq_some_iff] at hit
    obtain ⟨small,_⟩ := hit
    rw [address_count.1] at small
    obtain ⟨a,mem,idx⟩ := (from_number q n 0 x i).mpr (by omega)
    exact ⟨a,mem,congrArg Nat.succ idx⟩

theorem event_unique {a b : Event} (l : a ∈ events n 0 x q) (r : b ∈ events n 0 x q)
    (first : pathFor q (a.number+1) = some path)
    (second : pathFor q (b.number+1) = some path) : a = b :=
  by_number l r (Nat.succ.inj (path_injective first second))

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.event_positions
#print axioms JsProof.JSCert.Source.CallOrder.event_path
#print axioms JsProof.JSCert.Source.CallOrder.text_event_path
#print axioms JsProof.JSCert.Source.CallOrder.path_event
#print axioms JsProof.JSCert.Source.CallOrder.event_unique
