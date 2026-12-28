import Test262RegExpArrayCheck

/-! The expected array is allocated after exec returns. Two ordinary
writes add index and input. Its contents cannot supply any capture or
offset to the matcher. Subsequent calls use the final heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArray
open Objects
open Values (Datum Text)
open StringScripts (World getter)
open RegExpUnit (indexKey inputKey)
open RegExpMatchReject (put written)

structure Expected where
  entries : List Datum
  index : Datum
  input : Text
  brand : Option Bool
  deriving Lean.ToExpr

def items (x : Expected) : Arrays.Slots :=
  x.entries.map (fun d => some (.primitive d))

def make (h : World) (x : Expected) : Option (ObjectId × World) := do
  let arr ← Arrays.literal (some 1) (items x)
  let (i,t) := h.allocate arr
  let u ← put t i indexKey (.primitive x.index)
  let w ← put u i inputKey (.primitive (.text x.input))
  return (i,w)

def Made (h : World) (x : Expected) (i : ObjectId) (w : World) :=
  ∃ o t u, Arrays.literal (some 1) (items x) = some o ∧ h.allocate o = (i,t) ∧
    h.node i = none ∧ t.node i = some o ∧
    Arrays.lengthOf o = some (x.entries.length,true) ∧
    (∀ k, k < Arrays.maxLength → o.own (Assign.indexKey k) =
      (Arrays.slot (items x) k).map Descriptor.fresh) ∧
    Objects.Set getter t i indexKey (.primitive x.index) (.object i) 3 (.normal true,u) ∧
    Objects.Set getter u i inputKey (.primitive (.text x.input)) (.object i) 3 (.normal true,w)

theorem made (ok : make h x = some (i,w)) : Made h x i w := by
  obtain ⟨o,lit,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  obtain ⟨u,index,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,input,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  have length := (Arrays.literal_length lit).1
  rw [items,List.length_map] at length
  exact ⟨o,_,u,lit,rfl,h.allocate_fresh o,h.node_allocate o,length,
    Arrays.literal_slot lit,written index,written input⟩

def validate (h : World) (i : ObjectId) (x : Expected) : Option World := do
  let (a,t) ← make h x
  if inspect t ⟨i,a⟩ x.entries.length x.brand then some t else none

def Validated (h : World) (i : ObjectId) (x : Expected) (t : World) :=
  ∃ a, Made h x a t ∧ Observed t ⟨i,a⟩ x.entries.length x.brand

theorem validated (ok : validate h i x = some t) : Validated h i x t := by
  obtain ⟨⟨a,u⟩,created,done⟩ := Assign.bind_some_iff.mp ok
  dsimp only at done
  split at done
  next yes => cases done;exact ⟨a,made created,observed yes⟩
  next => cases done

end JsProof.Test262.RegExpArray
