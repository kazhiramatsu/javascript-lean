import JModelArrayChanges
import Test262ArraySpliceWrites

/-!
A successful fallback on the outer proxy includes a push into the
journal through the inner "get" trap. Both the post-trap invariant
and each subsequent lookup use the current heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SpliceTrap
open Test262 Test262.ArraySpliceWrites
open GeneratorMeta (key)
open IteratorCells (Memory)
open Objects.Proxies (Method Direct)
open Objects.Arrays.Forward (direct)
open Assignments (ascii)
variable {h t : Memory} {k : Objects.Key} {value : Objects.Value}

def Event (h : Memory) (name : Values.Text) (target : Nat) (u : Memory) :=
  api.link h outer = .live target inner ∧ api.link h target = .ordinary ∧
  observe h name = (.normal none,u) ∧
  Objects.Get IteratorCells.invoke h handler (key "get") (.object handler)
      h.nodes.length (.normal (.object callback),h) ∧
  Objects.Get IteratorCells.invoke h journal (key "push") (.object journal)
      h.nodes.length (.normal (.object pushId),h) ∧
  (∃ v, UpdateTrace.Run IteratorMutate.edit h
    ⟨.ends .push,.object journal,[.primitive (.text name)]⟩ 2 (.normal v,u)) ∧
  ∃ o, u.node blank = some o ∧ Objects.Proxies.honorsRead .undef (o.own (.string name)) = true

theorem forwarded {A : Type} {m : Method} {s : Values.Text} {x : A}
    {base : Direct IteratorCells.State A} {trap : Objects.Proxies.Trapped IteratorCells.State A}
    (label : trapName m = some s)
    (ok : Objects.Proxies.dispatch api m base trap h outer = some (.normal x,t)) :
    ∃ i u, Event h s i u ∧ base u i = some (.normal x,t) := by
  have head : api.link h outer = match h.extra.destinations with
      | i :: _ => .live i inner
      | [] => .revoked := rfl
  rw [Objects.Proxies.dispatch,head] at ok
  cases targets : h.extra.destinations with
  | nil => rw [targets] at ok; cases ok
  | cons i is =>
    rw [targets] at ok head
    dsimp only at ok head
    cases link : api.link h i with
    | revoked | live => rw [link] at ok; cases ok
    | ordinary =>
      have seek : api.lookup h inner m = observe h s := by
        rw [api]
        dsimp only
        rw [label]
        rfl
      rw [link,seek] at ok
      cases read : observe h s with
      | mk choice u =>
        rw [read] at ok
        cases choice with
        | normal fn =>
          cases fn with
          | none =>
            obtain ⟨get,⟨push,v,n,exec,limit⟩,valid⟩ := observed read
            exact ⟨i,u,⟨head,link,read,get,push,⟨v,UpdateTrace.run_iff.mpr ⟨n,exec,limit⟩⟩,valid⟩,ok⟩
          | some fn =>
            unfold observe at read
            generalize Objects.Proxies.get innerHooks IteratorCells.invoke h inner (.string s)
                (.object inner) = lookup at read
            cases lookup with
            | none => cases read
            | some out =>
              obtain ⟨status,_⟩ := out
              cases status with
              | normal v =>
                cases v with
                | primitive d => cases d <;> cases read
                | _ => cases read
              | _ => cases read
        | _ => cases ok

theorem defined {fields : Objects.Properties.Fields}
    (ok : Objects.Arrays.Forward.define branded api k fields h outer = some (.normal (),t)) :
    ∃ i u, Event h (ascii "defineProperty") i u ∧
      direct branded k fields u i = some (.normal (),t) :=
  forwarded (m := .define) rfl ok

theorem inspected {found}
    (ok : Objects.Proxies.own api h outer k = some (.normal found,t)) :
    ∃ i o, Event h (ascii "getOwnPropertyDescriptor") i t ∧
      t.node i = some o ∧ o.own k = found := by
  unfold Objects.Proxies.own at ok
  obtain ⟨i,u,event,look⟩ := forwarded (m := .own) rfl ok
  obtain ⟨o,node,eq⟩ := Objects.Assign.map_some look
  cases eq
  exact ⟨i,o,event,node,rfl⟩

def Write (h : Memory) (k : Objects.Key) (v : Objects.Value) (t : Memory) :=
  ∃ i a j o b l c fields, Event h (ascii "set") i a ∧
    Objects.Arrays.Forward.data branded api outer k v a i = some (.normal (),t) ∧
    Event a (ascii "getOwnPropertyDescriptor") j b ∧ b.node j = some o ∧
    Objects.Arrays.Forward.finish branded api outer k v (o.own k) b = some (.normal (),t) ∧
    Event b (ascii "defineProperty") l c ∧
    (fields = Objects.Arrays.Forward.fresh v ∨ fields = Objects.Arrays.Forward.only v) ∧
    direct branded k fields c l = some (.normal (),t)

theorem written (ok : Objects.Arrays.Forward.set branded api h outer k value = some (.normal (),t)) :
    Write h k value t := by
  unfold Objects.Arrays.Forward.set at ok
  obtain ⟨i,a,event,run⟩ := forwarded (m := .write) rfl ok
  have work := run
  unfold Objects.Arrays.Forward.data at work
  obtain ⟨_,_,step⟩ := Objects.Assign.bind_some_iff.mp work
  obtain ⟨_,_,step⟩ := Objects.Assign.bind_some_iff.mp step
  obtain ⟨_,_,step⟩ := Objects.Assign.bind_some_iff.mp step
  obtain ⟨⟨status,b⟩,lookup,final⟩ := Objects.Assign.bind_some_iff.mp step
  cases status with
  | normal found =>
    obtain ⟨j,o,inspect,node,rfl⟩ := inspected lookup
    change Objects.Arrays.Forward.finish branded api outer k value (o.own k) b = _ at final
    have output := final
    unfold Objects.Arrays.Forward.finish at output
    generalize o.own k = descriptor at output
    cases descriptor with
    | none =>
      obtain ⟨l,c,hit,last⟩ := defined output
      exact ⟨i,a,j,o,b,l,c,_,event,run,inspect,node,final,hit,.inl rfl,last⟩
    | some actual =>
      cases actual with
      | accessor => cases output
      | data _ writable _ _ =>
        cases writable with
        | false => cases output
        | true =>
          obtain ⟨l,c,hit,last⟩ := defined output
          exact ⟨i,a,j,o,b,l,c,_,event,run,inspect,node,final,hit,.inr rfl,last⟩
  | _ => cases final

end JsProof.JSCert.Registered.SpliceTrap
