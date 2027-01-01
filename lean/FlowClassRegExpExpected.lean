import FlowClassRegExpOrigin
import Test262RegExpArray

/-! The expected array is allocated after exec returns. Its own index
    and input properties cannot overwrite the observed array or its
    prototype link. No aliasing hypothesis is required. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpArray.ArrayFlow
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
open RegExpMatch.AccessFlow (path path_effect resolves load load_effect assign assign_effect assigned)
open RegExpCursor.CursorFlow (ArrayResult prepare prepare_effect prepared request request_effect
  request_iff origin)
open RegExpCursor (Context)
open RegExpUnit (indexKey inputKey)

def expected (x : Expected) : Code ObjectId :=
  fetch (Arrays.literal (some 1) (items x)) fun o =>
    (StringScripts.StringFlow.allocate o).bind fun i =>
    (assign i indexKey (.primitive x.index)).bind fun _ =>
    (assign i inputKey (.primitive (.text x.input))).bind fun _ => .done i

theorem expected_effect (x h) : effect (expected x) h = make h x := by
  rw [expected,make]
  apply Reads.visit
  intro o
  dsimp only [StringScripts.StringFlow.allocate,sequence,Flow.Linear.emit_effect,
    Option.bind_eq_bind,Option.bind_some]
  apply Flow.Linear.Gate.changed (assign_effect ..)
  intro u
  apply Flow.Linear.Gate.changed (assign_effect ..)
  intros
  rfl

theorem made_iff {h x i w} : make h x = some (i,w) ↔ Made h x i w := by
  refine ⟨made,?_⟩
  rintro ⟨o,t,u,lit,alloc,_,_,_,_,first,second⟩
  rw [make,lit]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [alloc]
  dsimp only
  rw [assigned.mpr first]
  dsimp only [Option.bind_some]
  rw [assigned.mpr second]
  rfl

theorem expected_iff {h x i w} : Runs machine (expected x) h i w ↔ Made h x i w := by
  rw [Flow.Linear.runs_iff,expected_effect,made_iff]

theorem keeps {h t : World} {i k v j} (apart : j ≠ i)
    (ok : Objects.Set StringScripts.getter h i k v (.object i) 3 (.normal true,t)) :
    t.node j = h.node j := by
  obtain ⟨hit,_,write⟩ := ok
  generalize hit.map Found.descriptor = d at write
  cases write with
  | absent data | data data =>
    cases data with
    | replace | create => exact Heap.node_setNode_other h apart _

theorem separate {h x i w actual} (before : ArrayResult h actual) (created : Made h x i w) :
    actual ≠ i ∧ x.entries.length ≤ Arrays.maxLength ∧ ArrayResult w actual := by
  obtain ⟨arr,node,parent⟩ := before
  obtain ⟨o,t,u,lit,alloc,fresh,_,_,_,first,second⟩ := created
  have apart : actual ≠ i := by
    intro eq
    subst i
    rw [fresh] at node
    cases node
  have small : (items x).length ≤ Arrays.maxLength := by
    by_cases bound : (items x).length ≤ Arrays.maxLength
    · exact bound
    rw [Arrays.literal,ite_eq_right bound] at lit
    cases lit
  rw [items,List.length_map] at small
  have preserved := Heap.allocate_preserves node o
  rw [alloc] at preserved
  refine ⟨apart,small,arr,?_,parent⟩
  rw [keeps apart second,keeps apart first]
  exact preserved

end JsProof.Test262.RegExpArray.ArrayFlow
