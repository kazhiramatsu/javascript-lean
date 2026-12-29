import Test262EntrySequenceStep

/-! Each handler checks both the receiver and the function identity.
Other calls cannot silently count as successes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EntrySequence
open Objects

def hook (r : Recording) (closure : Closure) (h : Store) (f i : ObjectId) : Reply :=
  if i == closure.owner && f == i+1 then first h closure
  else if i == closure.owner && f == i+2 then second r h closure
  else if decide (h.extra.key = some i) && f == i+1 then converted r h closure
  else unsupported h

def invoke (c : Code) : Calls State := fun f receiver args h =>
  match receiver,args with
  | .object i,[] =>
    if i == src && f == factory then make h
    else if decide (h.extra.iterator = some i) && f == i+1 then advance c.cases h
    else match c.style,h.extra.hooks with
      | some r,some closure => hook r closure h f i
      | _,_ => unsupported h
  | _,_ => unsupported h

def callable (h : Store) (f : ObjectId) :=
  f == factory || h.extra.iterator.any (fun i => f == i+1) ||
    h.extra.key.any (fun i => f == i+1)

def conversion (c : Code) : Conversion.Operations State where
  get h i k := get (invoke c) h i k (.object i) h.nodes.length
  callable h v := match v with
    | .object fn => callable h fn
    | _ => false
  call h fn receiver args := match fn with
    | .object f => some (invoke c f receiver args h)
    | _ => none

def propertyKey (c : Code) (h : Store) (v : Objects.Value) : Outcome State Key :=
  match Conversion.Exotic.run (conversion c) conversionSymbol h (some .string) v with
  | some (.normal (.primitive (.text name)),t) => (.normal (.string name),t)
  | some (.typeError,t) => (.typeError,t)
  | some (.throwValue e,t) => (.throwValue e,t)
  | _ => (.typeError,stop h)

theorem key_after (ok : Conversion.Exotic.Converts (conversion c) conversionSymbol h
    (some .string) v (.normal (string name),t)) :
    propertyKey c h v = (.normal (.string name),t) := by
  rw [propertyKey,Conversion.Exotic.run_iff.mpr ok];rfl

def policy (c : Code) : FromEntries.Policy State :=
  ⟨⟨invoke c,callable⟩,root,iteratorSymbol,propertyKey c⟩

theorem start (c : Code) (h : Store) : invoke c factory (.object src) [] h = make h := rfl

end JsProof.Test262.EntrySequence
