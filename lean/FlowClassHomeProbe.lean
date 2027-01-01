import FlowClassOrdinarySet
import FlowClassHomeBody

/-! A method call follows a normal property read. A setter observation
    reads the cell only after the ordinary write and its super call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedHome.HomeFlow
open Values (Text Number Datum)
open Objects (ObjectId Key Object)
open Flow (Runs)
open Flow.Linear (machine expansion effect runs_iff effect_of_implements)
open Flow.Effect (Implements)
open ComputedAccess (fold Steps)

variable {h t : Store}
open Flow.Linear (sequence lookup)

def cell : Objects.Completion Bool → Command Text
  | .normal true => .read fun h => Flow.Linear.fetch h.extra.cell .done
  | _ => .blocked "setter failed"

def stringResult : Reply → Command Text
  | .normal (.primitive (.text s)) => .done s
  | _ => .blocked "expected string"

def finish (home : ObjectId) (call : Bool) : Reply → Command Text
  | .normal v =>
    if call then
      match v with
      | .object id => (fire none id (.object home) []).bind stringResult
      | _ => .blocked "not a method"
    else stringResult (.normal v)
  | _ => .blocked "failed read"

def operand (home : ObjectId) (k : Key) (s : Store) (call : Bool) :
    Option Nat → Command Text
  | some n =>
    (Flow.OrdinaryAccess.set (fire (some n)) home k (number n) (.object home) s.nodes.length).bind cell
  | none =>
    (Flow.OrdinaryAccess.get (fire none) home k (.object home) s.nodes.length).bind (finish home call)

def probe (home : ObjectId) (p : Probe) : Command Text :=
  Flow.Linear.fetch (p.name.convert ⟨true,false⟩) fun k =>
  .read fun s => operand home k s p.invoke p.rhs

theorem method_result (s : Store) (home id : ObjectId) :
    effect (finish home true (.normal (.object id))) s =
      match invokeBody none id (.object home) [] s with
      | (.normal (.primitive (.text value)),u) => some (value,u)
      | _ => none := by
  simp only [finish,↓reduceIte]
  rw [sequence,effect_of_implements (dispatches ..)]
  rcases eq : invokeBody none id (.object home) [] s with ⟨⟨d|_|_⟩|_|_,_⟩ <;> try rfl
  cases d <;> rfl

theorem probe_effect (home p s) :
    effect (probe home p) s = p.actual home s := by
  rw [probe,Flow.Linear.lookup]
  unfold Probe.actual
  cases p.name.convert ⟨true,false⟩ with
  | none => rfl
  | some k =>
    simp only [Option.bind_eq_bind,Option.bind_some,effect]
    cases p.rhs with
    | some n =>
      rw [operand,sequence,effect_of_implements
        (Flow.OrdinaryAccess.set_iff (dispatches (some n)) ..)]
      dsimp only
      cases Objects.set (invokeBody (some n)) s home k (number n) (.object home) s.nodes.length with
      | none => rfl
      | some pair =>
        rcases pair with ⟨⟨_|_⟩|_|_,u⟩ <;> try rfl
        change effect (Flow.Linear.fetch u.extra.cell .done) u =
          (u.extra.cell >>= fun x => some (x,u))
        cases u.extra.cell <;> rfl
    | none =>
      rw [operand,sequence,effect_of_implements
        (Flow.OrdinaryAccess.get_iff (dispatches none) ..)]
      dsimp only
      cases Objects.get (invokeBody none) s home k (.object home) s.nodes.length with
      | none => rfl
      | some pair =>
        rcases pair with ⟨⟨d|id|_⟩|_|_,u⟩ <;> try rfl
        · cases p.invoke <;> cases d <;> rfl
        · cases p.invoke with
          | false => rfl
          | true => exact method_result u home id
        · cases p.invoke <;> rfl

end JsProof.Test262.ComputedHome.HomeFlow
