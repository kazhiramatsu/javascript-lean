import FlowCoercionMatch
import ObjectStringHintKey

/-!
The key conversion runs in the current world. The fast path for
a known primitive key refines exactly the same relation. In particular,
a symbol returned by a user conversion is never stringified.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.SourceConversion
open Objects (Outcome)
open Objects.Conversion (Operations Hint Attempts Ordinary candidate)
open Objects.Conversion.Exotic (absent argument)
open Proxy (Agrees lift)
variable {sys : Machine} {s t : World} {op : Operations Slots} {m : Module}
  {i : Nat} {k : Key} {r : Reply} {x : Val} {hint : Hint} {pref : Option Hint}

variable {sym : Nat}

theorem key_eq (v : Val) :
    propertyKey v = Objects.Conversion.StringKey.key primitiveText v := by
  cases v <;> rfl

def commit (v : Val) : Action Key :=
  match propertyKey v with
  | some k => Act.pure k
  | none => .blocked "computed field conversion"

theorem key_plan (m : Module) (x : Val) :
    Act.toKey m x = Act.bind (primitive m (some .string) x) commit := by
  cases x with
  | object => rfl
  | symbol => rfl
  | primitive d =>
    rw [Act.toKey,primitive.eq_def]
    dsimp only [Act.bind,Act.pure,Plan.bind,commit]
    cases propertyKey (.primitive d) <;> rfl

def commitHeap (v : Val) (h : Heap) : Option (Outcome Slots Key) :=
  (propertyKey v).map fun k => (.normal k,h)

theorem key_run (op : Operations Slots) (sym : Nat) (h : Heap) (x : Val) :
    Objects.Conversion.StringKey.run primitiveText op sym h x =
      (Objects.Conversion.Exotic.run op sym h (some .string) x).bind
        fun out => out.bind commitHeap := by
  unfold Objects.Conversion.StringKey.run
  cases Objects.Conversion.Exotic.run op sym h (some .string) x with
  | none => rfl
  | some pair =>
    obtain ⟨c,t⟩ := pair
    cases c with
    | normal v =>
      change (Objects.Conversion.StringKey.key primitiveText v).map _ = commitHeap v t
      rw [commitHeap,key_eq]
    | _ => rfl

theorem key_agrees (ready : Ready sys m op sym s (some .string) x) :
    Agrees sys (Act.toKey m x) s (Objects.Conversion.StringKey.run primitiveText op sym s.heap x) := by
  rw [key_plan,key_run]
  apply Agrees.chain (agrees ready)
  intro v h _
  unfold commit commitHeap
  cases propertyKey v with
  | none => exact Agrees.stops _
  | some => exact Runs.done

theorem key_iff {out : Exit Key} (ready : Ready sys m op sym s (some .string) x) :
    Runs sys (Act.toKey m x) s out t ↔
      ∃ c h, Objects.Conversion.StringKey.Converts primitiveText op sym s.heap x (c,h) ∧
        out = lift c ∧ t = {s with heap := h} := by
  rw [(key_agrees ready).iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Objects.Conversion.StringKey.run_iff Iff.rfl

end JsProof.Flow.SourceConversion
