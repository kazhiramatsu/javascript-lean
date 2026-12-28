import Test262ForInReturnLaws
import Test262ForInScopeOf

/-!
Read a property through ordinary search after assigning the
current key. Accumulate its string spelling, with an optional key
prefix for scripts that use key + object[key]. The normal assignment
completion contains the value written to the accumulator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInEval
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (Atom num)
open ForInReturn (Trace Body Outcome)

def fetch {S : Type} (h : Heap S) (id : Nat) (name : Text) : Option Atom := do
  let some ⟨_,.data v _ _ _⟩ ← Objects.search h id (.string name) 3 | none
  pure v

theorem fetched {S : Type} {h : Heap S} {id name v}
    (ok : fetch h id name = some v) (calls : Objects.Calls S) :
    Objects.Get calls h id (.string name) (.object id) 3 (.normal v,h) := by
  obtain ⟨hit,found,ok⟩ := Objects.ForIn.unpack ok
  cases hit with
  | none => cases ok
  | some hit =>
    obtain ⟨owner,d⟩ := hit
    cases d with
    | accessor => cases ok
    | data x w e c =>
      cases ok
      exact ⟨_,Objects.search_iff.mpr found,.data⟩

/-- Only primitive strings and the small positive integral numbers
one through four occur as values in this source grammar. -/
def display : Atom → Option Text
  | .primitive (.text t) => some t
  | other => if other = num 4 then some [52] else ForInScope.spelling other

structure State where
  index : Option Text := none
  output : Text := []
  deriving DecidableEq

def bindKey (k : Text) (h : Heap State) :=
  {h with extra := {h.extra with index := some k}}

def update (named : Bool) (h : Heap State) (k value : Text) : Heap State :=
  let word := if named then k ++ value else value
  {h with extra := ⟨some k,h.extra.output ++ word⟩}

def visit (id : Nat) (named : Bool) : Body State := fun k h => do
  let given := bindKey k h
  let field ← given.extra.index
  let v ← fetch given id field
  let word ← display v
  let next := update named given field word
  pure (.normal (some (.text next.extra.output)),next)

theorem visited {id named k h e t} (ok : visit id named k h = some (e,t)) :
    ∃ v s, fetch (bindKey k h) id k = some v ∧ display v = some s ∧
      t = update named h k s ∧ e = .normal (some (.text t.extra.output)) := by
  obtain ⟨key,bound,ok⟩ := Objects.ForIn.unpack ok
  cases bound
  obtain ⟨v,prop,ok⟩ := Objects.ForIn.unpack ok
  obtain ⟨s,word,ok⟩ := Objects.ForIn.unpack ok
  cases ok
  exact ⟨v,s,prop,word,rfl,rfl⟩

end JsProof.Test262.ForInEval
