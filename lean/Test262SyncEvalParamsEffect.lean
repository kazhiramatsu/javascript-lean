import Test262SyncEvalParamsCheck

/-!
The observable result follows from the parsed inner declaration and resolved parameter frame. On collision no initializer assignment or closure creation occurs. A successful body increments once and preserves the initial arguments slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
open AsyncEvalParams.Inner (Declaration Parsed)

def Block.completed (b : Block) : Receipt :=
  ⟨.text b.expected,b.saved.map Cell.text,1,.complete⟩

theorem Block.completed_exact (b : Block) (raw : Cell) (saved : Option Cell)
    (ok : b.Expected raw saved) : b.attempt raw saved = some b.completed := by
  obtain ⟨first,second,count⟩ := ok
  unfold attempt completed
  dsimp only
  rw [first,ite_eq_right (fun h => h rfl),count]
  cases call : b.saved with
  | none => rfl
  | some v =>
    rw [second v call]
    change (if Cell.text v ≠ .text v then _ else _) = _
    rw [ite_eq_right (fun h => h rfl)]
    rfl

structure Collision (t : Target) (d : Declaration) : Prop where
  inner : Parsed t.text d
  collision : ScopeEval.Clash d.name.spelling t.interval
  halted : ScopeEval.Instantiated false t.interval d.name.spelling .syntaxError
  caller : ∀ g, t.invoke g = some ⟨.syntaxError,t.start g⟩
  unchanged : ∀ g, (t.start g).global = g ∧ (t.start g).caller = none ∧
    (t.start g).saved = none

structure Completion (a : Arrow) (b : Block) (rhs : Option Text) : Prop where
  inner : Parsed a.text ⟨.arguments,rhs⟩
  unbound : AsyncEvalParams.lookup "arguments" a.frame = none
  launched : ScopeEval.Instantiated false (Target.arrow a).interval "arguments" .caller
  entered : ∀ g, (Target.arrow a).invoke g =
    some ⟨.ordinaryBody,scope g (Cell.initialize rhs) a.captures⟩
  lookups : ∀ g,
    let v := Cell.initialize rhs
    let state := (scope g v a.captures).enter b.binding
    Found state bodyChain (b.binding.shadows v) ∧
    state.invoke = (if a.captures then some v else none) ∧ state.global = g
  assertions : b.Expected (b.binding.shadows (Cell.initialize rhs))
    (if a.captures then some (Cell.initialize rhs) else none)
  exactResult : ∀ g, a.finish b g = some (b.completed,g)

def Program.Evidence : Program → Prop
  | .catches t err => err = .syntax ∧ ∃ d, Collision t d
  | .runs a b => ∃ rhs, Completion a b rhs

theorem Program.evidence {p : Program} (ok : p.Succeeds) : p.Evidence := by
  have expected := p.succeeds_iff.mp ok
  cases p with
  | catches t err =>
    obtain ⟨want,d,read,conflict⟩ := expected
    refine ⟨want,d,AsyncEvalParams.Inner.parsed read,conflict,.syntaxError conflict,?_,?_⟩
    · intro g
      rw [Target.invoke,read]
      exact t.skipped d g conflict
    · exact fun _ => ⟨rfl,rfl,rfl⟩
  | runs a b =>
    obtain ⟨pos,rhs,read,actual⟩ := expected
    refine ⟨rhs,AsyncEvalParams.Inner.parsed read,?_,?_,?_,?_,actual,?_⟩
    · rw [a.slot.1,pos]; rfl
    · have launch := (Target.arrow a).instantiated .arguments
      rw [Arrow.arguments,pos] at launch
      exact launch
    · intro g
      rw [Target.invoke,Target.text,read]
      exact arrow_started a rhs g pos
    · intro g
      obtain ⟨first,rest⟩ := body_lookup g (Cell.initialize rhs) a.captures b.binding
      exact ⟨found_iff.mp first,rest⟩
    · intro g
      rw [a.finished b g rhs pos read,Block.count,b.completed_exact _ _ actual]
      rfl

end JsProof.Test262.SyncEvalParams
