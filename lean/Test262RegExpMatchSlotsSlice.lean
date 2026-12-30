import Test262RegExpMatchSlotsLookup

/-! String.prototype.slice applied to actual coordinates from the match
result. The compared primitive is the method's returned value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchSlots
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open Assign (indexKey)
open RegExpExecArguments (read Saw saw)
open Strings (Position Executes)

def sliced (x : Input) (s : Slots) (n : Nat) (h : World) : Option World := do
  let u ← method x h
  let a ← coordinate u s.pairs n 0
  let b ← coordinate u s.pairs n 1
  let ⟨.normal d,t,_⟩ ← (Position.span .slice).run StringScripts.operations u x.receiver [a,b]
    | none
  guard (read t s.result (indexKey n) d)
  return t

def Sliced (x : Input) (s : Slots) (n : Nat) (h t : World) :=
  ∃ u a b d es, Method x h u ∧ Coordinate u s.pairs n 0 a ∧ Coordinate u s.pairs n 1 b ∧
    Executes StringScripts.operations u ((Position.span .slice).plan x.receiver [a,b])
      ⟨.normal d,t,es⟩ ∧ Saw t s.result (indexKey n) d

theorem slice_equal (ok : sliced x s n h = some t) : Sliced x s n h t := by
  obtain ⟨u,found,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨a,first,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨b,last,more⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨res,v,es⟩,computed,more⟩ := Assign.bind_some_iff.mp more
  cases res with
  | normal d =>
    obtain ⟨_,same,done⟩ := Assign.bind_some_iff.mp more
    cases done
    exact ⟨u,a,b,d,es,resolved found,observed first,observed last,
      Strings.run_iff.mp computed,saw (GeneratorMeta.guarded same)⟩
  | _ => cases more


end JsProof.Test262.RegExpMatchSlots
