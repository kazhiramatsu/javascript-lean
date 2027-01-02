import FlowClassCollectorIndex

/-! A successful native exec on the string operand chooses exactly the result determined by its code, input and live Number slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.RegExpExec (lastKey)
open Objects.PostTest (Action)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpCursor (Invoked argument)
open RegExpSteps (ops)
open StringScripts (World)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n j atPos : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text}

def answerAt (q : Loop) (n : Nat) :=
  q.receiver.code.seek q.input (.ofNat n)

theorem convert_text {str : Text} {lib : Strings.Ops StringScripts.State}
    (ok : Strings.Coerced lib h (.primitive (.text s)) .string lib.codec.asText
      (.normal str,t)) : str = s ∧ t = h := by
  have hit : (lib.codec.asText (.primitive (.text s))).map (fun x => (x,h)) =
      some (.normal str,t) := Strings.coerce_iff.mpr ok
  obtain ⟨result,cast,eq⟩ := Assign.map_some hit
  cases eq
  rw [Strings.Codec.asText] at cast
  obtain ⟨v,render,finish⟩ := Assign.bind_some_iff.mp cast
  change some s = some v at render
  cases render
  split at finish
  next => cases finish; exact ⟨rfl,rfl⟩
  next => cases finish

theorem selected {v : Objects.Value} (known : Layout q h n)
    (call : Invoked q.receiver .exec h (argument q.input) (.normal v,t)) :
    ∃ r, RegExpUnit.external r = v ∧
      RegExpCore.Committed ops q.receiver.code q.input q.receiver.id (answerAt q n)
        h (.normal r,t) := by
  obtain ⟨_,arg,x,eval,called⟩ := call
  cases eval
  rw [RegExpCursor.Called] at called
  cases called with
  | normal run external =>
    cases external
    refine ⟨_,rfl,?_⟩
    cases run with
    | @normal sub next _ convert exec =>
      obtain ⟨text,same⟩ := convert_text convert
      subst sub next
      obtain ⟨_,access⟩ := exec
      cases access with
      | normal read cast =>
        cases known.last.read.symm.trans (get_iff.mp read)
        cases cast with
        | normal number result =>
          have numeric : some (Objects.Completion.normal (Number.ofNat n),h) =
              some (_,_) := Strings.coerce_iff.mpr number
          cases numeric
          obtain ⟨_,picked,finish⟩ := result
          rw [answerAt,RegExpCore.seek_iff.mpr picked]
          exact finish

end JsProof.Test262.RegExpCollect.CollectionFlow
