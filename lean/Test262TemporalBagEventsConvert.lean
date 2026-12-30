import Test262TemporalBagEventsProxy

/-!
Calls to both accessors and both functions use the wrapper receiver
and no arguments. Symbol.toPrimitive misses on the fresh wrapper.
Only take the string route for a string primitive and the numeric
route for an exact Number. Direct values bypass wrapper creation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBagEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)

inductive Hint where
  | number | text | raw
  deriving Repr, Lean.ToExpr

def ops : Conversion.Operations State where
  get h i key := Objects.get getter h i key (.object i) h.nodes.length
  callable _ fn := match fn with
    | .object 7 | .object 8 => true
    | _ => false
  call h fn self args := match fn,self,args with
    | .object 7,.object 4,[] =>
      some (.normal h.extra.captured,push h (callLabel (h.extra.current ++ ascii ".valueOf")))
    | .object 8,.object 4,[] =>
      match h.extra.captured with
      | .primitive (.text s) =>
        some (.normal (.primitive (.text s)),push h (callLabel (h.extra.current ++ ascii ".toString")))
      | _ => none
    | _,_,_ => none

def convert (h : Store) (v : V) : Hint → Option (Outcome State V)
  | .raw => some (.normal v,h)
  | .text => Conversion.Exotic.run ops 0 h (some .string) v
  | .number => Conversion.Exotic.run ops 0 h (some .number) v

def initial (log : Events) : State := ⟨log,[],.undef⟩

def observe (b : Bag) (log : Events) (k : Text) (p : Hint) : Option (V × Events) := do
  let (.normal v,h) ← Proxies.get (observer b) getter (realm b (initial log)) 1 (.string k) (.object 1)
    | none
  let (.normal x,t) ← convert h v p | none
  return (x,t.extra.events)

def compatible (skip : Bool) (hint : Hint) : Scalar → Bool
  | .missing => true
  | .text _ => match hint with | .text => true | .raw => skip | _ => false
  | .integer n => match hint with
    | .number => decide (n.natAbs ≤ 2^53)
    | .raw => skip && decide (n.natAbs ≤ 2^53)
    | _ => false
  | .tenth _ _ => match hint with | .number => true | _ => false
  | .reference _ => match hint with | .raw => skip | _ => false
  | .flag _ => false

def labels (p : Text) (skip : Bool) (hint : Hint) : Scalar → Events
  | .missing => [getLabel p]
  | _ =>
    if skip then [getLabel p] else
    let m := p ++ (match hint with | .number => ascii ".valueOf" | _ => ascii ".toString")
    [getLabel p,getLabel m,callLabel m]

def doneState (b : Bag) (s : State) (k : Text) (hint : Hint) : State :=
  ⟨s.events ++ labels (b.path k) (b.skip k) hint (b.fetch k),b.path k,(b.fetch k).value⟩

private theorem assoc (log : Events) (a b c : Text) :
    log ++ [a,b,c] = ((log ++ [a]) ++ [b]) ++ [c] := by simp

theorem converted (b : Bag) (s : State) (k : Text) (hint : Hint)
    (ok : compatible (b.skip k) hint (b.fetch k) = true) :
    convert (realm b (post b s k)) (result (b.skip k) (b.fetch k).value) hint =
      some (.normal (b.fetch k).value,realm b (doneState b s k hint)) := by
  unfold post doneState
  generalize b.fetch k = v at ok ⊢
  generalize b.skip k = j at ok ⊢
  cases v <;> cases hint <;> cases j <;>
    first | rfl | (solve | cases ok) | (simp only [labels, Bool.false_eq_true, ↓reduceIte]; rw [assoc]; rfl)

theorem observed (b : Bag) (k : Text) (hint : Hint)
    (ok : compatible (b.skip k) hint (b.fetch k) = true) (log : Events) :
    observe b log k hint =
      some ((b.fetch k).value,log ++ labels (b.path k) (b.skip k) hint (b.fetch k)) := by
  unfold observe
  rw [proxy_get]
  dsimp only [Bind.bind,Option.bind]
  rw [converted b _ k hint ok]
  rfl

end JsProof.Test262.TemporalBagEvents
