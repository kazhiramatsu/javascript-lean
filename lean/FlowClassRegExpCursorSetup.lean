import FlowClassRegExpAllocate
import FlowClassStringFlagGetter
import FlowClassDescriptorDefine
import Test262RegExpCursor

/-! A partial lastIndex descriptor is allocated and populated before
    Object.defineProperty converts it. The converted fields keep their
    own absent/present bits, including the absent value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCursor.CursorFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)
open RegExpMatch.AccessFlow (path path_effect check_effect assign assign_effect assigned)
open RegExpSteps (ops)
open StringMatchIterator (builtinExec)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
open RegExpExec (lastKey)
open StringFlags.FlagFlow (handler handles)
open StringScripts.StringFlow (allocate entries entries_effect)
open Flow.DescriptorEffect (define define_iff)

def literalFields (xs : RegExpMatch.Fields) : Code ObjectId :=
  (allocate (StringScripts.proto 0)).bind fun i =>
    (entries (StringScripts.proto 0) xs).bind fun o =>
    .read fun h => .write (h.setNode i o) (.done i)

theorem record_effect (xs h) : effect (literalFields xs) h = RegExpMatch.fields h xs := by
  rw [literalFields,sequence,allocate,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some,RegExpMatch.fields]
  apply receiving (entries_effect ..)
  intros
  rfl

def descriptor := literalFields [(PrimitiveHome.key "writable",.datum (.flag false))]

def protect (i : ObjectId) : Code Unit :=
  descriptor.bind fun d =>
    (define .object (StringFlags.hooks {}) (handler {}) 3 (.object i) lastKey (.object d)).bind fun
    | .normal (.object j) => expectTrue (decide (i = j))
    | _ => .blocked "unsuccessful lastIndex definition"

theorem protect_effect (i h) : effect (protect i) h = (lock h i).map receipt := by
  rw [protect,lock]
  apply Flow.Linear.Gate.value (show effect descriptor h = writable h from record_effect _ h)
  intro d t
  apply Flow.Linear.Gate.value (effect_of_implements
    (define_iff (hooks := StringFlags.hooks {}) (handles {}) .object 3
      (.object i) lastKey (.object d)) t)
  intro result u
  rcases result with (_|j|_)|_|_ <;> try rfl
  dsimp only
  by_cases yes : i = j
  · rw [decide_eq_true yes,ite_eq_left yes]
    rfl
  rw [decide_eq_false yes,ite_eq_right yes]
  rfl

theorem locked_iff {i h t} : lock h i = some t ↔ Locked h i t := by
  refine ⟨locked,?_⟩
  rintro ⟨d,u,first,second⟩
  rw [lock,first]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [second]
  dsimp only [Option.bind_some]
  rw [ite_eq_left rfl]

def setup (i : ObjectId) : Setup → Code Unit
  | .clean => .done ()
  | .given d => assign i lastKey (.primitive d)
  | .lock => protect i

theorem setup_iff {i x h t} : Runs machine (setup i x) h () t ↔ Prepared h i x t := by
  cases x with
  | clean => exact ⟨fun run => (Runs.done_iff.mp run).2,fun eq => Runs.done_iff.mpr ⟨rfl,eq⟩⟩
  | given d =>
    exact (Flow.Linear.Commands.exact_run (assign_effect i lastKey (.primitive d) h)).trans assigned
  | lock => exact (Flow.Linear.Commands.exact_run (protect_effect i h)).trans locked_iff

end JsProof.Test262.RegExpCursor.CursorFlow
