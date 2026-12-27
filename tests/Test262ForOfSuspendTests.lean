import Test262ForOfSuspend
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Suspend.Tests

def accepts {α β : Type} (d : Profile α β) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match d.read ts with
    | some p => d.check p
    | none => false
  | .error _ => false


def setup (expr : String) :=
  "function* values(){yield 12;}var dataIterator=values();" ++
  "var controlIterator=(function*(){for(var x of dataIterator){" ++
  "i++;" ++ expr ++ ";j++;}k++;})();var i=0;var j=0;var k=0;"

def turn (j k : String) :=
  "controlIterator.next();assert.sameValue(i,1,'entered');" ++
  "assert.sameValue(j," ++ j ++ ",'left');assert.sameValue(k," ++ k ++ ",'finished');"

theorem complete : accepts profile (setup "yield*values()" ++ turn "0" "0" ++
    turn "1" "1") = true := by kernel_rfl

theorem short : accepts profile (setup "yield" ++ turn "0" "0") = false := by kernel_rfl

theorem late : accepts profile (setup "yield" ++ turn "0" "0" ++
    turn "1" "1" ++ turn "1" "1") = false := by kernel_rfl

theorem too_early : accepts profile (setup "yield" ++ turn "1" "0" ++
    turn "1" "1") = false := by kernel_rfl

theorem shared_cursor : accepts profile (setup "yield*dataIterator" ++ turn "0" "0" ++
    turn "1" "1") = false := by kernel_rfl

theorem restricted : accepts profile (setup "yield\n*values()" ++ turn "0" "0" ++
    turn "1" "1") = false := by kernel_rfl

theorem extra : accepts profile (setup "yield" ++ turn "0" "0" ++
    turn "1" "1" ++ "k++;") = false := by kernel_rfl

def exampleCode := Code.mk (.num 8) [.num 3,.num 7] .cleanup true

theorem delegated_values :
    (drain exampleCode 10 exampleCode.start).map Prod.fst =
      some [.num 8,.num 3,.num 7,.num 8,.num 3,.num 7,.num 8,.num 3,.num 7] :=
  by kernel_rfl

theorem delegated_marks :
    (drain exampleCode 10 exampleCode.start).map (fun out => out.2.marks) =
      some ⟨3,3,3,1⟩ := by kernel_rfl

theorem needs_done : drain exampleCode 9 exampleCode.start = none := by kernel_rfl

theorem before_leave :
    (drive exampleCode 3 exampleCode.start).map (fun out => out.2.marks) =
      [⟨1,0,0,0⟩,⟨1,0,0,0⟩,⟨1,0,0,0⟩] := by kernel_rfl


end JsProof.Test262.ForOf.Suspend.Tests

#print axioms JsProof.Test262.ForOf.Suspend.Place
#print axioms JsProof.Test262.ForOf.Suspend.Place.guarded
#print axioms JsProof.Test262.ForOf.Suspend.Code
#print axioms JsProof.Test262.ForOf.Suspend.Code.values
#print axioms JsProof.Test262.ForOf.Suspend.Code.before
#print axioms JsProof.Test262.ForOf.Suspend.Code.more
#print axioms JsProof.Test262.ForOf.Suspend.Marks
#print axioms JsProof.Test262.ForOf.Suspend.Marks.enter
#print axioms JsProof.Test262.ForOf.Suspend.Marks.leave
#print axioms JsProof.Test262.ForOf.Suspend.Marks.finish
#print axioms JsProof.Test262.ForOf.Suspend.Event
#print axioms JsProof.Test262.ForOf.Suspend.entry
#print axioms JsProof.Test262.ForOf.Suspend.exitEvents
#print axioms JsProof.Test262.ForOf.Suspend.Control
#print axioms JsProof.Test262.ForOf.Suspend.State
#print axioms JsProof.Test262.ForOf.Suspend.Code.start
#print axioms JsProof.Test262.ForOf.Suspend.openRound
#print axioms JsProof.Test262.ForOf.Suspend.resume
#print axioms JsProof.Test262.ForOf.Suspend.frozen
#print axioms JsProof.Test262.ForOf.Suspend.entered
#print axioms JsProof.Test262.ForOf.Suspend.later
#print axioms JsProof.Test262.ForOf.Suspend.final
#print axioms JsProof.Test262.ForOf.Suspend.catch_path
#print axioms JsProof.Test262.ForOf.Suspend.normal_finally
#print axioms JsProof.Test262.ForOf.Suspend.emit
#print axioms JsProof.Test262.ForOf.Suspend.remaining
#print axioms JsProof.Test262.ForOf.Suspend.width
#print axioms JsProof.Test262.ForOf.Suspend.emitted_length
#print axioms JsProof.Test262.ForOf.Suspend.delegated
#print axioms JsProof.Test262.ForOf.Suspend.direct
#print axioms JsProof.Test262.ForOf.Suspend.Corresponds
#print axioms JsProof.Test262.ForOf.Suspend.advances
#print axioms JsProof.Test262.ForOf.Suspend.drain
#print axioms JsProof.Test262.ForOf.Suspend.drain_iff
#print axioms JsProof.Test262.ForOf.Suspend.drained
#print axioms JsProof.Test262.ForOf.Suspend.exact
#print axioms JsProof.Test262.ForOf.Suspend.between
#print axioms JsProof.Test262.ForOf.Suspend.expected
#print axioms JsProof.Test262.ForOf.Suspend.Valid
#print axioms JsProof.Test262.ForOf.Suspend.initial
#print axioms JsProof.Test262.ForOf.Suspend.round_end
#print axioms JsProof.Test262.ForOf.Suspend.open_valid
#print axioms JsProof.Test262.ForOf.Suspend.preserved
#print axioms JsProof.Test262.ForOf.Suspend.invariant_pause
#print axioms JsProof.Test262.ForOf.Suspend.final_marks
#print axioms JsProof.Test262.ForOf.Suspend.exact_output
#print axioms JsProof.Test262.ForOf.Suspend.Probe
#print axioms JsProof.Test262.ForOf.Suspend.Request
#print axioms JsProof.Test262.ForOf.Suspend.Probe.agrees
#print axioms JsProof.Test262.ForOf.Suspend.Request.agrees
#print axioms JsProof.Test262.ForOf.Suspend.Client
#print axioms JsProof.Test262.ForOf.Suspend.Reply
#print axioms JsProof.Test262.ForOf.Suspend.drive
#print axioms JsProof.Test262.ForOf.Suspend.compare
#print axioms JsProof.Test262.ForOf.Suspend.Client.eval
#print axioms JsProof.Test262.ForOf.Suspend.Client.valid
#print axioms JsProof.Test262.ForOf.Suspend.History
#print axioms JsProof.Test262.ForOf.Suspend.histories
#print axioms JsProof.Test262.ForOf.Suspend.History.marked
#print axioms JsProof.Test262.ForOf.Suspend.replies_exact
#print axioms JsProof.Test262.ForOf.Suspend.all_observed
#print axioms JsProof.Test262.ForOf.Suspend.yieldPart
#print axioms JsProof.Test262.ForOf.Suspend.protectedPart
#print axioms JsProof.Test262.ForOf.Suspend.readBody
#print axioms JsProof.Test262.ForOf.Suspend.readCode
#print axioms JsProof.Test262.ForOf.Suspend.readProbe
#print axioms JsProof.Test262.ForOf.Suspend.readRequests
#print axioms JsProof.Test262.ForOf.Suspend.read
#print axioms JsProof.Test262.ForOf.Suspend.profile
#print axioms JsProof.Test262.ForOf.Suspend.delegate
#print axioms JsProof.Test262.ForOf.Suspend.data_start
#print axioms JsProof.Test262.ForOf.Suspend.delegate_start
#print axioms JsProof.Test262.ForOf.Suspend.delegate_resume
#print axioms JsProof.Test262.ForOf.Suspend.delegate_exhausted
#print axioms JsProof.Test262.ForOf.Suspend.checked
#print axioms JsProof.Test262.ForOf.Suspend.Tests.complete
#print axioms JsProof.Test262.ForOf.Suspend.Tests.short
#print axioms JsProof.Test262.ForOf.Suspend.Tests.late
#print axioms JsProof.Test262.ForOf.Suspend.Tests.too_early
#print axioms JsProof.Test262.ForOf.Suspend.Tests.shared_cursor
#print axioms JsProof.Test262.ForOf.Suspend.Tests.restricted
#print axioms JsProof.Test262.ForOf.Suspend.Tests.extra
#print axioms JsProof.Test262.ForOf.Suspend.Tests.delegated_values
#print axioms JsProof.Test262.ForOf.Suspend.Tests.delegated_marks
#print axioms JsProof.Test262.ForOf.Suspend.Tests.needs_done
#print axioms JsProof.Test262.ForOf.Suspend.Tests.before_leave
