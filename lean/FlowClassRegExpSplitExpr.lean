import FlowClassRegExpSplitBorrow
import FlowClassRegExpCursorSetup
import Test262RegExpSplitValue

/-! Evaluate a local variable on each access. A conversion object
    registers its valueOf method before exposing the object identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

open RegExpCursor.CursorFlow (literalFields record_effect)

def value : Expr → Code V
  | .datum d => .done (.primitive d)
  | .symbol k => (path k.name).bind fun _ => .done (.symbol k.symbol.id)
  | .variableName n => .read fun h => fetch (localVar h n) .done
  | .converting reply => (literalFields (conversion reply)).bind fun i => .done (.object i)

theorem value_effect (e h) : effect (value e) h = evaluate h e := by
  cases e with
  | datum => rfl
  | symbol k => rw [value,(path_effect ..).thenDo]; rfl
  | variableName n =>
    rw [value,effect,evaluate]
    cases localVar h n <;> rfl
  | converting reply =>
    rw [value,sequence,record_effect,evaluate]
    cases RegExpMatch.fields h (conversion reply) <;> rfl

theorem value_iff {e h v t} :
    Runs machine (value e) h v t ↔ Evaluated h e v t := by
  rw [Flow.Linear.runs_iff,value_effect]
  refine ⟨evaluated,?_⟩
  intro seen
  cases seen with
  | datum => rfl
  | symbol _ ready => rw [evaluate,ite_eq_left (resolves.mpr ready)]
  | variableName hit => rw [evaluate,hit]; rfl
  | converting made _ => rw [evaluate,made]; rfl

def mutate : Mutation → Code Unit
  | none => .done ()
  | some (name,e) => (value e).bind fun v =>
    .read fun h => .write (write h name v) (.done ())

theorem mutate_iff {u h t} :
    Runs machine (mutate u) h () t ↔ Changed h u t := by
  constructor
  · intro ran
    cases u with
    | none => cases ran; exact .none
    | some pair =>
      obtain ⟨v,z,first,last⟩ := Runs.bind_iff.mp ran
      rw [Runs.read_iff,Runs.write_iff] at last
      cases last
      exact .write (value_iff.mp first) (read_back ..)
  intro known
  cases known with
  | none => exact .done
  | write init _ => exact .bind (value_iff.mpr init) (.read (.write .done))

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
