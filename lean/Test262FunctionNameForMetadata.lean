import Test262FunctionNameForForm

/-! ECMA-262 §§15.2–15.9 and 10.2.9. Only the name slot is observed. Async forms share the same initial descriptor as ordinary functions or arrows. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameFor
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)

def title (f : Form) (hint : Text) : Text :=
  match f.label with
  | some x => FunctionMetadata.ascii x
  | none => hint

def initial := FunctionMetadata.blank
def nameKey := FunctionMetadata.key "name"
def noGetter : Calls Unit := fun _ _ _ h => (.typeError,h)

def Created (f : Form) (hint : Text) :=
  ∃ s o, FunctionMetadata.instantiate initial f.metadata hint .data = some (1,s) ∧
    initial.h.node 1 = none ∧ s.h.node 1 = some o ∧
    o.own nameKey = some (.data (.primitive (.text (title f hint))) false false true) ∧
    Get noGetter (FunctionMetadata.projected s) 1 nameKey (.object 1) 1
      (.normal (.primitive (.text (title f hint))),FunctionMetadata.projected s)

theorem inferred (f : Form) (hint : Text) :
    f.metadata.title hint .data = title f hint := by
  obtain ⟨_,tag⟩ := f
  cases tag <;> rfl

theorem creation (f : Form) (hint : Text) :
    ∃ s o, FunctionMetadata.instantiate initial f.metadata hint .data = some (1,s) ∧
    s.h.node 1 = some o ∧
    o.own nameKey = some (.data (.primitive (.text (title f hint))) false false true) := by
  rw [←inferred]
  let obj := f.metadata.slots hint .data
  let t := (f.metadata.allocate initial hint .data).2
  let instanceProto : Object := {properties :=
    [(FunctionMetadata.key "constructor",.data (.object 1) true false true)]}
  let root := obj.put (FunctionMetadata.key "prototype") (.data (.object 2) false false false)
  let both := (t.allocate instanceProto).2
  let made := {both with h := both.h.setNode 1 root}
  have ordinary : FunctionMetadata.instantiate initial f.metadata hint .data = some (1,t) ∨
      FunctionMetadata.instantiate initial f.metadata hint .data = some (1,made) := by
    unfold FunctionMetadata.instantiate
    split
    · right; rfl'
    · left; rfl'
  cases ordinary with
  | inl done => exact ⟨t,obj,done,rfl,FunctionMetadata.slots_name ..⟩
  | inr done =>
    refine ⟨made,root,done,?_,?_⟩
    · rfl'
    · rw [Object.own_put_other _ (show nameKey ≠ FunctionMetadata.key "prototype" from by decide)]
      exact FunctionMetadata.slots_name ..

theorem created (f : Form) (hint : Text) : Created f hint := by
  obtain ⟨s,o,built,node,own⟩ := creation f hint
  exact ⟨s,o,built,rfl,node,own,_,.own node own,.data⟩

end JsProof.Test262.FunctionNameFor
