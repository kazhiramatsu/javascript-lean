import FlowClassStringPairInitial
import FlowLocaleInvoke

/-! GetV looks up the property on the boxed target but keeps the original
    primitive as receiver. The subsequent operand sees the resulting heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPair.PairFlow
open Objects (Key)
open Flow.Linear (effect sequence machine fetch insist isolate)
open Flow.Linear.Query (Reads)
open StringScripts (World State)
open StringScripts.StringFlow (Code V fire fires)
open GeneratorMeta (key num)
open StringCreation.CreationFlow (call call_iff kind kind_reads verify verify_effect)

open Flow.LocaleInvocation (Methods Models lookup lookup_iff)

def methods : Methods State where
  get i k receiver := Flow.OrdinaryAccess.get fire i k receiver 3
  call _ _ _ := .blocked "no method calls in GetV"

theorem models : Models methods reads where
  get i k v := Flow.OrdinaryAccess.get_iff fires i k v 3
  call _ _ _ := by
    intro h out t
    rw [Flow.Linear.runs_iff]
    exact Iff.rfl

def load (v : V) (k : Key) : Code V := (Flow.LocaleInvocation.lookup reads methods v k).bind fun
  | .normal value => .done value
  | _ => .blocked "abrupt property read"

theorem load_effect (v k h) : effect (load v k) h = property h v k := by
  rw [load,sequence,Flow.Linear.effect_of_implements (lookup_iff models v k),property]
  cases Objects.Invocation.getV reads h v k with
  | none => rfl
  | some pair =>
    rcases pair with ⟨(_|_|_),_⟩ <;> rfl

def value (e : StringPair.Env) : Operand → Code V
  | .name x => fetch (e.lookup x) .done
  | .access x field => fetch (e.lookup x) fun v => load v (key field)
  | .kind x => fetch (e.lookup x) fun v =>
      (kind v).bind fun s => .done (.primitive (.text s))
  | .literal s => .done (.primitive (.text s))
  | .count n => .done (num n)
  | .global => load (.object 36) (key "String")

theorem value_effect (e x h) : effect (value e x) h = operand e h x := by
  cases x with
  | name x =>
    rw [value,operand]
    cases e.lookup x <;> rfl
  | access x field =>
    rw [value,operand]
    cases e.lookup x with
    | none => rfl
    | some => exact load_effect ..
  | kind x =>
    rw [value,operand]
    cases e.lookup x with
    | none => rfl
    | some v =>
      rw [fetch,sequence,kind_reads]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases StringCreation.typeName h v <;> rfl
  | global => exact load_effect ..
  | _ => rfl

theorem obtained {e x h v t} :
    Flow.Runs machine (value e x) h v t ↔ Obtained e h x (v,t) := by
  rw [Flow.Linear.runs_iff,value_effect,operand_iff]

end JsProof.Test262.StringPair.PairFlow
