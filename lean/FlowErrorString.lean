import FlowErrorCause

/-!
Error.prototype.toString performs two effectful reads in order.
No successful message lookup is assumed when the name fails. The
pure codec covers strings, numbers, BigInts and the other primitives.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Errors
open Objects (Outcome)
open Objects.ErrorText (nameKey messageKey defaultName)
open Values (Text)
open Proxy (Agrees lift)

variable {sys : Machine} {m : Module} {s t : World} {x : Val} {i : Nat} {k : Key}
  {op : Objects.Strings.Ops Slots} {call : Objects.Calls Slots} {fallback : Text} {r : Reply}

def Readable (sys : Machine) (m : Module) (call : Objects.Calls Slots) (s : World)
    (i : Nat) (k : Key) : Prop :=
  Agrees sys (Act.readAt m i k) s (Objects.get call s.heap i k (.object i) s.heap.nodes.length) ∧
  ∀ j h, Objects.get call s.heap i k (.object i) s.heap.nodes.length ≠ some (.normal (.object j),h)

def Ready (sys : Machine) (m : Module) (op : Objects.Strings.Ops Slots)
    (call : Objects.Calls Slots) (s : World) : Val → Prop
  | .object i =>
    op.codec = codec ∧ Readable sys m call s i nameKey ∧
    ∀ name h, Objects.ErrorText.field op call s.heap i nameKey defaultName = some (.normal name,h) →
      Readable sys m call {s with heap := h} i messageKey
  | _ => True

theorem render_agrees (same : op.codec = codec) (primitive : ∀ i, x ≠ .object i) :
    Agrees sys (render x) s (Objects.Strings.toText op s.heap x) := by
  unfold Objects.Strings.toText
  rw [same]
  have start : Objects.Conversion.Exotic.run op.conversion op.toPrimitive s.heap
      (some .string) x = some (.normal x,s.heap) := by
    cases x with
    | object i => exact False.elim (primitive i rfl)
    | _ => rfl
  unfold Objects.Strings.coerce render
  rw [start]
  dsimp only [Option.bind_eq_bind,Option.bind,Outcome.bind]
  cases codec.asText x with
  | none => exact Agrees.stops _
  | some c => exact Runs.done

theorem field_agrees (same : op.codec = codec) (read : Readable sys m call s i k) :
    Agrees sys (field m i k fallback) s (Objects.ErrorText.field op call s.heap i k fallback) := by
  unfold field Objects.ErrorText.field
  apply Agrees.chain read.1
  intro v h hit
  by_cases absent : v = .undef
  · subst v; exact Runs.done
  · rw [ite_eq_right absent,ite_eq_right absent]
    apply render_agrees same
    intro j eq; cases eq; exact read.2 j _ hit

theorem finish_agrees {name : Text} (same : op.codec = codec)
    (read : Readable sys m call s i messageKey) :
    Agrees sys (Act.bind (field m i messageKey []) fun msg =>
      let result := Objects.ErrorText.join name msg
      if Objects.Strings.allowed result then Act.pure (text result)
      else .blocked "error string length") s (Objects.ErrorText.finish op call s.heap i name) := by
  unfold Objects.ErrorText.finish
  apply Agrees.chain (field_agrees same read)
  intro msg h _
  dsimp only
  cases ok : Objects.Strings.allowed (Objects.ErrorText.join name msg) with
  | false => exact Agrees.stops _
  | true => exact Runs.done

theorem display_agrees (ready : Ready sys m op call s x) :
    Agrees sys (display m x) s (Objects.ErrorText.invoke op call s.heap x) := by
  cases x with
  | primitive | symbol => exact Runs.done
  | object i =>
    obtain ⟨same,read,more⟩ := ready
    rw [display,Objects.ErrorText.invoke]
    apply Agrees.chain (field_agrees same read)
    exact fun name h seen => finish_agrees same (more name h seen)

theorem display_iff (ready : Ready sys m op call s x) :
    Runs sys (display m x) s r t ↔
      ∃ c h, Objects.ErrorText.Invoked op call s.heap x (c,h) ∧
        r = lift c ∧ t = {s with heap := h} := by
  rw [(display_agrees ready).iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Objects.ErrorText.invoke_iff Iff.rfl

end JsProof.Flow.Errors
