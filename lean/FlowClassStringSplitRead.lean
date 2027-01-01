import FlowClassStringSplitArray

/-! Each indexed read is justified by an own data descriptor. The same
    gather loop samples charAt on the original string, with the index
    bounded by the UTF-16 length. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplit.SplitFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open Flow.StringProtocol (getV_iff)

def entry (i : ObjectId) (j : Nat) : Code Text :=
  (get i (Assign.indexKey j)).bind fun
  | .normal (.primitive (.text s)) => .done s
  | _ => .blocked "missing string field"

def sample (i : ObjectId) : Code (List Text) :=
  .read fun h => fetch (h.node i) fun o =>
    fetch (Arrays.lengthOf o) fun pair => gather (entry i) 0 pair.1

theorem sampled {i xs o} {h : World} (node : h.node i = some o) (dense : Dense o xs) :
    effect (sample i) h = some (xs,h) := by
  rw [sample,effect,node]
  change effect (fetch (Arrays.lengthOf o) fun pair => gather (entry i) 0 pair.1) h = _
  rw [dense.2.2.1]
  apply gather_all (item := entry i)
  intro j bound
  rw [entry,sequence,get_effect,StringScripts.lookup,Objects.get,search,node]
  dsimp only
  rw [(dense.2.2.2 j bound).1]
  rfl

def charAt (s : Text) (j : Nat) : Code Text :=
  .read fun _ => match Strings.Point.charAt.answer s (.natural j) with
  | .text unit => .done unit
  | _ => .blocked "unexpected charAt result"

theorem from_subject (s : Text) (h : World) :
    effect (gather (charAt s) 0 s.length) h = some (chars s,h) := by
  have size : (chars s).length = s.length := by rw [chars,List.length_map]
  have eq : ∀ j (hj : j < (chars s).length), effect (charAt s j) h = some ((chars s)[j],h) := by
    intro j hj
    have bound := hj
    rw [size] at bound
    rw [charAt,effect,(Strings.one_unit bound).1,char s j hj bound]
    rfl
  have out := gather_all eq
  rw [size] at out
  exact out

theorem units_equal {s : Text} {xs : List Text} (size : xs.length = s.length)
    (calls : ∀ i (hi : i < xs.length), Strings.Point.charAt.answer s (.natural i) = .text xs[i]) :
    xs = chars s := by
  have eq : effect (gather (charAt s) 0 xs.length) initial = some (xs,initial) := by
    apply gather_all
    intro j hj
    rw [charAt,effect,calls j hj]
    rfl
  rw [size,from_subject] at eq
  exact congrArg Prod.fst (Option.some.inj eq.symm)

end JsProof.Test262.StringSplit.SplitFlow
