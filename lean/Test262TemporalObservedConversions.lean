import Test262TemporalObservedTrap
import ObjectTemporalObservedCause
import ObjectExoticPrimitive

/-!
After the ordinary Get on the target the observer may return a fresh
wrapper. GetMethod on Symbol.toPrimitive misses. The preferred method
is a getter, and the resulting callable closes over the saved primitive.
Both calls require the wrapper receiver and the empty argument list.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalObserved
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

open TemporalOptions (fieldKey)

def hint : Hint → Conversion.Hint
  | .text => .string
  | .number => .number

def ops : Conversion.Operations State where
  get h i key := Objects.get getter h i key (.object i) h.nodes.length
  callable _ fn := match fn with
    | .object 7 | .object 8 => true
    | _ => false
  call h fn self args := match fn,self,args with
    | .object 7,.object 4,[] => some (.normal h.extra.captured,push h (.invoke h.extra.current .number))
    | .object 8,.object 4,[] =>
      -- Only primitive strings need rendering on this path.
      match h.extra.captured with
      | .primitive (.text s) => some (.normal (.primitive (.text s)),push h (.invoke h.extra.current .text))
      | _ => none
    | _,_,_ => none

def initial (log : List Event) : State := ⟨log,.unit,.undef⟩

def critical (b : Bag) (log : List Event) (k : Field) : Option (Objects.Value × List Event) := do
  let h := realm b (initial log)
  let (.normal v,u) ← Proxies.get observer getter h 1 (fieldKey k) (.object 1) | none
  let (.normal x,t) ← Conversion.Exotic.run ops 0 u (some (hint (preferred k))) v | none
  return (x,t.extra.events)

variable {b : Bag} {k : Field} {v : Entry}

theorem no_symbol (b : Bag) (s : State) (sym : SymbolId) :
    ops.get (realm b s) 4 (.symbol sym) = some (.normal .undef,realm b s) := rfl

def complete (s : State) (k : Field) (v : Entry) : State :=
  ⟨s.events ++ observe k v,k,v.value⟩

theorem number_hint {n : Nat} (ok : supported k (.natural n) = true) : preferred k = .number := by
  cases k <;> first | rfl | cases ok

private theorem labels (log : List Event) (k : Field) (x : Hint) :
    log ++ [.read k,.getter k x,.invoke k x] =
      ((log ++ [.read k]) ++ [.getter k x]) ++ [.invoke k x] := by
  simp [List.append_assoc]

theorem converted (b : Bag) (s : State) (k : Field) (v : Entry) (ok : supported k v = true) :
    Conversion.Exotic.Converts ops 0 (realm b (post s k v)) (some (hint (preferred k)))
      (result v.value) (.normal v.value,realm b (complete s k v)) := by
  apply Conversion.Exotic.run_iff.mp
  cases v with
  | absent => rfl
  | text x =>
    unfold complete
    rw [observe,labels]
    cases preferred k <;> rfl
  | natural x =>
    unfold complete
    rw [observe,labels,number_hint ok]
    rfl

theorem critical_get (log : List Event) (hit : fetch k b = some v) (ok : supported k v = true) :
    critical b log k = some (v.value,log ++ observe k v) := by
  dsimp only [critical]
  rw [proxy_get (initial log) hit]
  dsimp only [Bind.bind,Option.bind]
  rw [Conversion.Exotic.run_iff.mpr (converted b (initial log) k v ok)]
  rfl

end JsProof.Test262.TemporalObserved
