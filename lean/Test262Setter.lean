import Test262SetterExec

/-! Every observed method comes with the receiver, arguments and trace.
Searches and direct constructor reads recover the existing invocation
and OrdinaryGet relations. The heap retained by a statement is passed
unchanged to the next derivation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SetterScripts
open Objects

variable {functions : CallbackScripts.Table} {m t : Machine}

def Invoked (functions : CallbackScripts.Table) (m : Machine) (c : CallbackScripts.Call)
    (out : Outcome State V) : Prop :=
  ∃ r start tr, c.request m.heap = some (r,start) ∧
    ArrayCallback.Executes (ops m.entries functions) start r tr ∧
    tr.events.length ≤ SearchScripts.budget ∧ (tr.result,tr.heap) = out

theorem invoke_iff {c : CallbackScripts.Call} {out : Outcome State V} :
    executeCall functions m c = some out ↔ Invoked functions m c out := by
  rw [executeCall,Assign.bind_some_iff]
  constructor
  · rintro ⟨⟨r,start⟩,ready,done⟩
    obtain ⟨tr,steps,room,eq⟩ := ArrayCallback.invoke_iff.mp done
    exact ⟨r,start,tr,ready,steps,room,eq⟩
  · rintro ⟨r,start,tr,ready,steps,room,eq⟩
    exact ⟨_,ready,ArrayCallback.invoke_iff.mpr ⟨_,steps,room,eq⟩⟩

theorem Invoked.unique {c : CallbackScripts.Call} {a b : Outcome State V}
    (one : Invoked functions m c a) (two : Invoked functions m c b) : a = b :=
  Option.some.inj ((invoke_iff.mpr one).symm.trans (invoke_iff.mpr two))

def Performs (functions : CallbackScripts.Table) (m : Machine) (s : Statement) (t : Machine) : Prop :=
  match s with
  | .ordinary source =>
    ∃ after, CallbackScripts.Performs functions m.heap source after ∧ t = {m with heap := after}
  | .observe c want =>
    ∃ result h after, Invoked functions m c (result,h) ∧ want.finish h result = some after ∧
      t = {m with heap := after}
  | .search c neg v =>
    ∃ x h after, SearchEffects.Invoked m.heap c (.normal x,h) ∧ compare x h neg v = some after ∧
      t = {m with heap := after}
  | .readArray k neg v =>
    ∃ x h after, get m.entries m.heap ArrayScripts.arrayCtor k = some (.normal x,h) ∧
      Get (total m.entries) m.heap ArrayScripts.arrayCtor k (.object ArrayScripts.arrayCtor)
        m.heap.nodes.length (.normal x,h) ∧
      compare x h neg v = some after ∧ t = {m with heap := after}
  | _ => step functions m s = some t

theorem step_iff {s : Statement} : step functions m s = some t ↔ Performs functions m s t := by
  cases s with
  | ordinary source =>
    constructor
    · intro ok
      obtain ⟨after,ran,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact ⟨_,(CallbackScripts.step_iff _ _ _ _).mp ran,rfl⟩
    · rintro ⟨after,ran,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,(CallbackScripts.step_iff _ _ _ _).mpr ran,rfl⟩
  | observe c want =>
    constructor
    · intro ok
      obtain ⟨⟨value,h⟩,called,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨after,seen,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      exact ⟨_,_,_,invoke_iff.mp called,seen,rfl⟩
    · rintro ⟨_,_,_,called,seen,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,invoke_iff.mpr called,Assign.bind_some_iff.mpr ⟨_,seen,rfl⟩⟩
  | search c neg v =>
    constructor
    · intro ok
      obtain ⟨⟨result,h⟩,called,rest⟩ := Assign.bind_some_iff.mp ok
      cases result with
      | normal x =>
        obtain ⟨after,seen,eq⟩ := Assign.bind_some_iff.mp rest
        cases eq
        exact ⟨_,_,_,(SearchEffects.call_iff _ _ _).mp called,seen,rfl⟩
      | _ => cases rest
    · rintro ⟨_,_,_,called,seen,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,(SearchEffects.call_iff _ _ _).mpr called,
        Assign.bind_some_iff.mpr ⟨_,seen,rfl⟩⟩
  | readArray k neg v =>
    constructor
    · intro ok
      obtain ⟨⟨result,h⟩,called,rest⟩ := Assign.bind_some_iff.mp ok
      cases result with
      | normal x =>
        obtain ⟨after,seen,eq⟩ := Assign.bind_some_iff.mp rest
        cases eq
        exact ⟨_,_,_,called,get_result called,seen,rfl⟩
      | _ => cases rest
    · rintro ⟨_,_,_,called,_,seen,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,called,Assign.bind_some_iff.mpr ⟨_,seen,rfl⟩⟩
  | _ => rfl

inductive Sequence (functions : CallbackScripts.Table) : Machine → List Statement → Machine → Prop where
  | done {x : Machine} : Sequence functions x [] x
  | next {x y : Machine} : Performs functions x s y → Sequence functions y ss u → Sequence functions x (s :: ss) u

theorem execute_iff {ss : List Statement} :
    execute functions m ss = some t ↔ Sequence functions m ss t := by
  induction ss generalizing m with
  | nil => exact ⟨fun eq => by cases eq; exact .done,fun ok => by cases ok; rfl⟩
  | cons s tail ih =>
    rw [execute,Assign.bind_some_iff]
    constructor
    · rintro ⟨_,first,rest⟩
      exact .next (step_iff.mp first) (ih.mp rest)
    · intro ran
      cases ran with
      | next first rest => exact ⟨_,step_iff.mpr first,ih.mpr rest⟩

theorem Sequence.unique {ss : List Statement} {u : Machine}
    (one : Sequence functions m ss t) (two : Sequence functions m ss u) : t = u :=
  Option.some.inj ((execute_iff.mpr one).symm.trans (execute_iff.mpr two))

def Completes (ss : List Statement) : Prop :=
  admitted ss = true ∧ ∃ fns start t, hoist ss = some (fns,start) ∧ Sequence fns ⟨start,[]⟩ ss t

theorem check_iff {ss : List Statement} : check ss = true ↔ Completes ss := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨closed,ran⟩
    cases done : run ss with
    | none => rw [done] at ran; cases ran
    | some t =>
      obtain ⟨⟨fns,start⟩,init,ok⟩ := Assign.bind_some_iff.mp done
      exact ⟨closed,_,_,_,init,execute_iff.mp ok⟩
  · rintro ⟨closed,_,_,t,init,ok⟩
    have done : run ss = some t := Assign.bind_some_iff.mpr ⟨_,init,execute_iff.mpr ok⟩
    rw [done]
    exact ⟨closed,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some ss ∧ Completes ss

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens} {ss : List Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some ss)
    (ok : check ss = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,ss,lexedWith _ bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.SetterScripts
