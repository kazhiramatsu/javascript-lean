import Test262JSONAmbient
import Test262JSONInspection

/-! Execute JSON.parse in an already initialized realm. The live heap
can contain host projections of captured objects before JSON data.
Inputs must satisfy both the UTF-16 grammar and the data construction
relation on the same exact ASCII text. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONLive
open Objects
open Values (Text)
open GeneratorMeta (V Store)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

def parse (live : Store) (xs : Text) : Option (V × Store) := do
  let .true ← JSONGrammar.valid xs | none
  guard (xs.all (fun u => u < 128))
  let source := String.ofList (xs.map Char.ofNat)
  guard (decide (GeneratorMeta.ascii source = xs))
  ModuleJSON.Data.parse live source

theorem parsed {live xs v h} (ok : parse live xs = some (v,h)) :
    JSONGrammar.Valid xs ∧ JSONAmbient.Actual live xs v h := by
  unfold parse at ok
  obtain ⟨valid,grammar,rest⟩ := bind_some_iff.mp ok
  cases valid with
  | false => cases rest
  | true =>
    obtain ⟨_,_,rest⟩ := bind_some_iff.mp rest
    obtain ⟨_,exactText,body⟩ := bind_some_iff.mp rest
    obtain ⟨tail,read,done⟩ := ModuleJSON.Data.consumed body
    exact ⟨JSONGrammar.syntax_valid grammar,_,tail,of_decide_eq_true
      (acceptedGuard exactText),read,done⟩

theorem created {live xs v h} (prior : JSONHeap.Created live)
    (body : JSONAmbient.Actual live xs v h) : JSONHeap.Created h := by
  obtain ⟨source,tail,eq,run,done⟩ := body
  exact JSONHeap.read_created _ prior run

variable {S : Type}

def run (live : Store) (body : Text) (extra : S) (make : Store → Reviver.Ops S)
    (observe : V → Store → Outcome S V → Bool) : Bool :=
  match parse live body with
  | none => false
  | some (v,h) =>
    (Reviver.start (make h) 64 .es2025 0 (JSONReviver.initial h extra) v).any (observe v h)

def Execution (live : Store) (body : Text) (extra : S) (make : Store → Reviver.Ops S)
    (observe : V → Store → Outcome S V → Prop) : Prop :=
  ∃ root h out, JSONGrammar.Valid body ∧ JSONAmbient.Actual live body root h ∧
    Reviver.Both (make h) 64 0 (JSONReviver.initial h extra) root out ∧ observe root h out

theorem execution {live body} {extra : S} {make : Store → Reviver.Ops S}
    {f : V → Store → Outcome S V → Bool} {P : V → Store → Outcome S V → Prop}
    (free : ∀ source, Reviver.Independent (make source))
    (valid : ∀ {root source out}, f root source out = true → P root source out)
    (ok : run live body extra make f = true) : Execution live body extra make P := by
  unfold run at ok
  cases raw : parse live body with
  | none => rw [raw] at ok; cases ok
  | some pair =>
    obtain ⟨root,input⟩ := pair
    rw [raw] at ok
    dsimp only at ok
    cases step : Reviver.start (make input) 64 .es2025 0 (JSONReviver.initial input extra) root with
    | none => rw [step] at ok; cases ok
    | some out =>
      rw [step] at ok
      obtain ⟨grammar,actual⟩ := parsed raw
      exact ⟨root,input,out,grammar,actual,(Reviver.both_iff (free input)).mp step,valid ok⟩

def raised {A : Type} (s : Heap S) : Outcome S A :=
  let (id,t) := s.allocate {}
  (.throwValue (.object id),t)

theorem raised_fresh {A : Type} (s : Heap S) :
    raised (A:=A) s =
      (.throwValue (.object s.nodes.length),{s with nodes := s.nodes ++ [{}]}) := rfl

end JsProof.Test262.JSONLive
