import FlowClassLinearScope
import IteratorSpread

/-! Separate effect boundaries for GetMethod, iterator creation,
    NextMethod capture, next(), done and value. Every abrupt exit keeps
    the state returned by that exact operation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Iteration
open JsProof.Spread (Ops Receipt Record Access End Start Move)
open Linear (Code emit effect machine runs_iff sequence emit_effect)

variable {S E M I R A : Type}

def opening (ops : Ops S E M I R A) : Code S (Except (End E) (Record I M)) :=
  (emit ops.method).bind fun
    | .error e => .done (.error (.abrupt .method e))
    | .ok fn => (emit (fun s => ops.iterator s fn)).bind fun
      | .error e => .done (.error (.abrupt .iterator e))
      | .ok it => (emit (fun s => ops.capture s it)).bind fun
        | .error e => .done (.error (.abrupt .capture e))
        | .ok next => .done (.ok ⟨it,next⟩)

def nextValue (ops : Ops S E M I R A) (r : Record I M) : Code S (Except (End E) A) :=
  (emit (fun s => ops.advance s r.iterator r.method)).bind fun
    | .error e => .done (.error (.abrupt .advance e))
    | .ok packet => (emit (fun s => ops.done s packet)).bind fun
      | .error e => .done (.error (.abrupt .done e))
      | .ok true => .done (.error .exhausted)
      | .ok false => (emit (fun s => ops.value s packet)).bind fun
        | .error e => .done (.error (.abrupt .value e))
        | .ok x => .done (.ok x)

def opened : Start S E I M → Except (End E) (Record I M) × S
  | .ready r s => (.ok r,s)
  | .failed phase e s => (.error (.abrupt phase e),s)

def moved : Move S E A → Except (End E) A × S
  | .item x t => (.ok x,t)
  | .stop exit t => (.error exit,t)

theorem opening_effect (ops : Ops S E M I R A) (s : S) :
    effect (opening ops) s = some (opened (Spread.acquire ops s)) := by
  rw [opening,sequence,emit_effect,Spread.acquire]
  rcases ops.method s with ⟨err|fn,t⟩
  · rfl
  simp only [Option.bind_eq_bind,Option.bind_some,sequence,emit_effect]
  rcases ops.iterator t fn with ⟨err|it,u⟩
  · rfl
  simp only [Option.bind_eq_bind,Option.bind_some,sequence,emit_effect]
  rcases ops.capture u it with ⟨_|_,_⟩ <;> rfl

theorem next_effect (ops : Ops S E M I R A) (r : Record I M) (s : S) :
    effect (nextValue ops r) s = some (moved (Spread.stepValue ops r s)) := by
  rw [nextValue,sequence,emit_effect,Spread.stepValue]
  rcases ops.advance s r.iterator r.method with ⟨err|packet,t⟩
  · rfl
  simp only [Option.bind_eq_bind,Option.bind_some,sequence,emit_effect]
  rcases ops.done t packet with ⟨err|⟨_|_⟩,u⟩ <;> try rfl
  simp only [Option.bind_eq_bind,Option.bind_some,sequence,emit_effect]
  rcases ops.value u packet with ⟨_|_,_⟩ <;> rfl

end JsProof.Flow.Iteration
