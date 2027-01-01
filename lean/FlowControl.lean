import FlowRules

/-!
A finalizer inherits the body's exact outgoing state, including mutations
on an abrupt path. Its own post-state is kept even when the old control
transfer resumes. Only a throw enters a catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

def resume (first : Exit Unit) : Exit Unit → Exit Unit
  | .ok _ => first
  | .error e => .error e

variable {sys : Machine} {s u t : World} {body after : Action Unit}
  {x y z : Exit Unit} {name : Option String} {v : Val}
  {post : Post World (Exit Unit)}

theorem Runs.cleanup (first : Runs sys body s x u) (last : Runs sys after u y t) :
    Runs sys (Act.cleanup body after) s (resume x y) t := by
  unfold Act.cleanup
  apply first.bind
  apply last.bind
  cases y <;> exact .done

theorem Runs.cleanup_iff :
    Runs sys (Act.cleanup body after) s z t ↔
      ∃ x u y, Runs sys body s x u ∧ Runs sys after u y t ∧ resume x y = z := by
  constructor
  · intro h
    unfold Act.cleanup at h
    obtain ⟨a,w,first,tail⟩ := Runs.bind_iff.mp h
    obtain ⟨b,r,last,done⟩ := Runs.bind_iff.mp tail
    have same : Runs sys (.done (resume a b)) r z t := by
      cases b <;> exact done
    have ⟨rfl,rfl⟩ := Runs.done_iff.mp same
    exact ⟨_,_,_,first,last,rfl⟩
  · rintro ⟨_,_,_,first,last,rfl⟩
    exact first.cleanup last

theorem wp.cleanup :
    wp sys (Act.cleanup body after) post s ↔
      wp sys body (fun x u => wp sys after (fun y t => post (resume x y) t) u) s := by
  constructor
  · rintro ⟨z,t,run,ok⟩
    obtain ⟨x,u,y,first,last,rfl⟩ := Runs.cleanup_iff.mp run
    exact ⟨_,_,first,_,_,last,ok⟩
  · rintro ⟨x,u,first,y,t,last,ok⟩
    exact ⟨_,_,first.cleanup last,ok⟩

def caughtFrame (name : Option String) (v : Val) : Frame :=
  name.toList.map fun x => ⟨x,v,true⟩

variable {m : Module}

theorem Runs.caught (first : Runs sys body s (.error (.throwValue v)) u)
    (handle : Runs sys (Act.scope (caughtFrame name v) after) u y t) :
    Runs sys (Act.handler m body name after) s y t := by
  unfold Act.handler
  exact first.bind handle

def handlerStep (m : Module) (name : Option String) (after : Action Unit) : Exit Unit → Action Unit
  | .error (.throwValue v) => Act.scope (caughtFrame name v) after
  | .error .typeError => Errors.handle m .typeError name after
  | .error .rangeError => Errors.handle m .range name after
  | .error .referenceError => Errors.handle m .reference name after
  | .error .syntaxError => Errors.handle m .syntaxError name after
  | v => .done v

theorem handler_eq (body : Action Unit) (name : Option String) (after : Action Unit) :
    Act.handler m body name after = body.bind (handlerStep m name after) := rfl

theorem wp.catchStep :
    wp sys (Act.handler m body name after) post s ↔
      wp sys body (fun x u => wp sys (handlerStep m name after x) post u) s := by
  rw [handler_eq,wp.bind_iff]

end JsProof.Flow
