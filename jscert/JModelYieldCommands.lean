import JModelYieldRequestVisits

/-!
Script setup and comparisons are separate from the delegated calls. A comparison evaluates its right term in the exact heap left by the left term. A saved response updates that heap before the next command.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Delegation
open Test262
open YieldDelegate (Query Response Event Phase Host Receipt)
open Flow (Runs Visits)

open YieldDelegate (Memory Instruction Entry Observation Driver Command Step V)
open Flow.Linear (Code effect store update update_eq sequence action)

def ordinary : Command → Code Memory Unit
  | .set _ x init =>
    (Flow.Plan.action (fun h => init.eval h) "initializer").bind fun v =>
      update fun h => h.set x v
  | c => update fun h => c.ordinary h

theorem setup (h : Memory) (c : Command) : store (ordinary c) h = c.ordinary h := by
  cases c with
  | set =>
    rw [ordinary,Flow.Linear.store_bind,action,Command.ordinary]
    generalize YieldDelegate.Initial.eval _ _ = r
    cases r with
    | none => rfl
    | some => exact update_eq _ _
  | _ => exact update_eq _ _

def compare (a b : YieldDelegate.Term) : Code Memory (List Entry) :=
  (Flow.Plan.action (fun h => a.eval h) "left operand").bind fun x =>
  (Flow.Plan.action (fun h => b.eval h) "right operand").bind fun y =>
    if x = y then .done [.same x y] else .blocked "different values"

def accept (d : Driver) (obs : Observation) : Code Memory (List Entry) :=
  (update fun h => d.accept h obs.outcome).bind fun _ => .done [.request d obs]

def instruction : Instruction → VM (List Entry)
  | .basic c => localCode ((ordinary c).bind fun _ => .done [])
  | .ask d n => (request n).bind fun obs => localCode (accept d obs)
  | .compare a b => localCode (compare a b)

variable {s t : Memory} {ins : Instruction} {xs : List Entry}

theorem setup_eq (c : Command) (s : Memory) :
    effect ((ordinary c).bind fun _ => .done ([] : List Entry)) s =
      (c.ordinary s).map (fun u => ([],u)) := by
  rw [Flow.Linear.resume,setup]
  cases c.ordinary s <;> rfl

theorem accept_eq (d : Driver) (o : Observation) (s : Memory) :
    effect (accept d o) s = (d.accept s o.outcome).map (fun u => ([.request d o],u)) := by
  rw [accept,Flow.Linear.resume,update_eq]
  cases d.accept s o.outcome <;> rfl

theorem action_iff : Runs sys (instruction ins) s xs t ↔ Step s ins (xs,t) := by
  constructor
  · intro h
    cases ins with
    | basic c =>
      rw [instruction,local_iff,setup_eq] at h
      cases hit : c.ordinary s with
      | none => rw [hit] at h; cases h
      | some => rw [hit] at h; cases h; exact .basic hit
    | ask d n =>
      rw [instruction,Runs.bind_iff] at h
      obtain ⟨obs,u,run,seen⟩ := h
      rw [local_iff,accept_eq] at seen
      cases hit : d.accept u obs.outcome with
      | none => rw [hit] at seen; cases seen
      | some => rw [hit] at seen; cases seen; exact .request (request_iff.mp run) hit
    | compare a b =>
      rw [instruction,local_iff,compare,sequence,action] at h
      obtain ⟨⟨x,u⟩,left,rest⟩ := YieldDelegate.unpack h
      dsimp only at rest
      rw [sequence,action] at rest
      obtain ⟨⟨y,_⟩,right,done⟩ := YieldDelegate.unpack rest
      dsimp only at done
      by_cases same : x = y
      · rw [ite_eq_left same] at done
        cases done
        exact .same left right same
      · rw [ite_eq_right same] at done; cases done
  · intro h
    cases h with
    | basic hit => rw [instruction,local_iff,setup_eq,hit]; rfl
    | request call hit =>
      rw [instruction,Runs.bind_iff]
      refine ⟨_,_,request_iff.mpr call,?_⟩
      rw [local_iff,accept_eq,hit]
      rfl
    | same left right eq =>
      rw [instruction,local_iff,compare,sequence,action,left]
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [sequence,action,right]
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [ite_eq_left eq]; rfl

end JsProof.JSCert.Registered.Delegation
