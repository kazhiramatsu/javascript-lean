import FlowGeneratorMethodResult

/-!
Each driver command contributes its actual event sequence. Operands are
evaluated from left to right and the second operand sees the memory left
by the first. The exception handler requires a real reentrant call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMethodComposition
open GeneratorMethod (Memory Frame Running Boundary Journey Move Tick V Status Next Delivery)
open Flow (Runs)

open GeneratorMethod (Command Event Step Report)

def command : Command → Task (List Event)
  | .reserve xs => .read fun h => .write (h.reserve xs) (.done [])
  | .define _ defs => .read fun h => .write (h.register defs) (.done [])
  | .set decl x e => (initial e).bind fun r =>
      .read fun h => fetch (h.save decl x r.value) fun t => .write t (.done r.events)
  | .same a b => (observe a).bind fun left => (observe b).bind fun right =>
      insist (Properties.same left.value right.value)
        (.done (left.events ++ right.events ++ [.same left.value right.value]))
  | .own x k => .read fun h => fetch (h.reply x) fun r =>
      insist (r.object.own k.key).isSome (.done [.own])
  | .throws n => (invoke n).bind fun d =>
      match d.result with
      | .typeError => .done [d.event,.caught]
      | .normal _ => .blocked "TypeError expected"

variable {h t : Memory} {c : Command} {es : List Event}

theorem step (run : Runs machine (command c) h es t) : Step h c ⟨t,es⟩ := by
  cases c with
  | reserve =>
    cases Runs.write_iff.mp (Runs.read_iff.mp run)
    exact .reserve
  | define =>
    cases Runs.write_iff.mp (Runs.read_iff.mp run)
    exact .define
  | set =>
    obtain ⟨r,_,prepare,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨made,rfl⟩ := initial_iff.mp prepare
    obtain ⟨_,saved,last⟩ := fetch_iff.mp (Runs.read_iff.mp rest)
    cases Runs.write_iff.mp last
    exact .set made saved
  | same =>
    obtain ⟨_,_,first,rest⟩ := Runs.bind_iff.mp run
    obtain ⟨left,rfl⟩ := observe_iff.mp first
    obtain ⟨_,_,second,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨right,rfl⟩ := observe_iff.mp second
    obtain ⟨check,done⟩ := insist_iff.mp last
    cases done
    exact .same left right ((Properties.same_iff _ _).mp check)
  | own =>
    obtain ⟨r,found,last⟩ := fetch_iff.mp (Runs.read_iff.mp run)
    cases (insist_iff.mp last).2
    exact .own found (r.read _)
  | throws =>
    obtain ⟨⟨v,c,u⟩,_,first,last⟩ := Runs.bind_iff.mp run
    obtain ⟨inv,rfl⟩ := invoke_iff.mp first
    cases c with
    | normal => cases last
    | typeError => cases last; exact .throws inv (inv.error rfl)

theorem execute_step {r : Report} (did : Step h c r) :
    Runs machine (command c) h r.events r.memory := by
  cases did with
  | reserve | define => exact .read (.write .done)
  | set made saved => exact Runs.bind_iff.mpr ⟨_,_,initial_iff.mpr ⟨made,rfl⟩,
      .read (fetch_iff.mpr ⟨_,saved,.write .done⟩)⟩
  | same left right eq => exact Runs.bind_iff.mpr ⟨_,_,observe_iff.mpr ⟨left,rfl⟩,
      Runs.bind_iff.mpr ⟨_,_,observe_iff.mpr ⟨right,rfl⟩,
        insist_iff.mpr ⟨(Properties.same_iff _ _).mpr eq,.done⟩⟩⟩
  | own found read =>
    refine .read (fetch_iff.mpr ⟨_,found,insist_iff.mpr ⟨?_,.done⟩⟩)
    rw [read]; rfl
  | throws inv _ => exact Runs.bind_iff.mpr ⟨_,_,invoke_iff.mpr ⟨inv,rfl⟩,.done⟩

theorem command_iff : Runs machine (command c) h es t ↔ Step h c ⟨t,es⟩ :=
  ⟨step,fun did => execute_step did⟩

theorem caught_self {n : Next} (clean : h.Clean) (run : Runs machine (command (.throws n)) h es t) :
    ∃ x, n.receiver = .variable x ∧ t.iterator x = some .completed :=
  (step run).reentered_self clean

end JsProof.Test262.GeneratorMethodComposition
