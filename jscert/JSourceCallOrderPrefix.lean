import JSourceCallOrderMachine

/-!
Recover the responsible call from each prefix of the ordered VM log.
A loop test belongs to the most recent invocation. The invocation itself
is also the most recent one in the prefix ending at that request.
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
open Flow (Request World Reply Action)
variable {A B : Type} {a : A} {b : B} {u : World}
  {xs ys : List Point} {plan : Action A} {next : A → Action B}

variable {event : Event} {a : Probe} {prior later : List Probe}

def invocation : Point → Bool
  | (.invoke _ _ _,_) => true
  | _ => false

theorem single (a : Event) (s : World) :
    (a.points s).filter invocation = [(a.request,s)] := by
  have skip : ∀ w z cmds, (loops w z cmds).filter invocation = [] := by
    intro w z cmds
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨op,t⟩ mem
    obtain ⟨_,_,_,_,rfl,_⟩ := loops_iff.mp mem
    exact Bool.false_ne_true
  rw [Event.points,List.filter_cons,skip]
  rfl

theorem invocations (q : Code) (n : Nat) (x : Flow.Val) (s : World) :
    (emitted q n x s).filter invocation =
      (events n 0 x q).map (fun a => (a.request,s)) := by
  rw [emitted_eq,trace,List.filter_flatMap]
  generalize events n 0 x q = xs
  induction xs with
  | nil => rfl
  | cons a rest ih => rw [List.flatMap_cons,single,ih]; rfl

theorem before_flat {α β : Type} {f : α → List β} {items : List α} {first rest : List β} {item : β}
    (eq : items.flatMap f = first ++ item :: rest) :
    ∃ earlier a pre post, first = earlier ++ pre ∧ f a = pre ++ item :: post := by
  induction items generalizing first with
  | nil => cases first <;> cases eq
  | cons a items ih =>
    rw [List.flatMap_cons,List.append_eq_append_iff] at eq
    rcases eq with ⟨ls,rfl,tail⟩|⟨bs,head,tail⟩
    · obtain ⟨earlier,owner,pre,post,rfl,found⟩ := ih tail
      exact ⟨f a ++ earlier,owner,pre,post,(List.append_assoc _ _ _).symm,found⟩
    · cases bs with
      | nil =>
        obtain ⟨earlier,owner,pre,post,absent,found⟩ := ih (first := []) tail.symm
        obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp absent.symm
        exact ⟨first,owner,[],post,(List.append_nil _).symm,found⟩
      | cons b bs =>
        have same := (List.cons.inj tail).1
        subst b
        exact ⟨[],a,first,bs,rfl,head⟩

def batch (s : World) (event : Event) : List Probe :=
  (event.points s).map (fun x => ⟨event,x.1,x.2⟩)

theorem batch_code (s : World) (event : Event) : (batch s event).map point = event.points s := by
  simp [point,batch,Function.comp_def]

theorem prefix_call (eq : batch s event = prior ++ a :: later) :
    ((prior.map point ++ [point a]).filter invocation) = [(a.owner.request,s)] := by
  have mem : a ∈ batch s event := eq.symm ▸ List.mem_append_right prior (.head _)
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  have full := single event s
  rw [← batch_code,eq,List.map_append,List.map_cons,← List.singleton_append,
    ← List.append_assoc,List.filter_append,List.append_eq_singleton_iff] at full
  rcases full with ⟨empty,_⟩|⟨done,_⟩
  · have head := congrArg List.head? eq
    cases prior with
    | nil =>
      have same := Option.some.inj head
      rw [← same] at empty
      cases empty
    | cons first rest =>
      have same := Option.some.inj head
      have check : invocation (point first) = true := by rw [← same]; rfl
      simp [check] at empty
  · exact done

theorem latest (eq : candidates q n x s = prior ++ a :: later) :
    ((prior.map point ++ [point a]).filter invocation).getLast? = some (a.owner.request,s) := by
  obtain ⟨earlier,event,pre,post,rfl,head⟩ :=
    before_flat (f := batch s) (items := events n 0 x q) eq
  rw [List.map_append,List.append_assoc,List.filter_append,prefix_call head,List.getLast?_append]
  rfl

end JsProof.JSCert.Source.CallOrder

#print axioms JsProof.JSCert.Source.CallOrder.single
#print axioms JsProof.JSCert.Source.CallOrder.invocations
#print axioms JsProof.JSCert.Source.CallOrder.before_flat
#print axioms JsProof.JSCert.Source.CallOrder.batch_code
#print axioms JsProof.JSCert.Source.CallOrder.prefix_call
#print axioms JsProof.JSCert.Source.CallOrder.latest
