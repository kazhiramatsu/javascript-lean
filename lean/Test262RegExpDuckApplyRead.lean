import Test262RegExpDuckApplySyntax

/-! Check the complete callback and both method bodies. The write
inside valueOf and the two post-call values come from three distinct
source operands. A modified expected value cannot change the update. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3900000
namespace JsProof.Test262.RegExpDuckApply
open Objects
open Values (Text Number)
open StringScripts (World State)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpDuck (Instance construct Constructed constructed dispatch basePaths initial
  reflectId applyId flag FlagRead flag_read advances Advances advances_read
  Completed completed finished)
open RegExpExecMatrix (Row Signed Hook setup Prepared prepared)
open RegExpIterator (globalId)
open RegExpExec (lastKey)
open PrimitiveHome (key)
open RegExpDuck (Header declaration consume)

def view : Item → Option Header
  | .part h => some h
  | _ => none

def table (rev : List Row) : List Item → Option (List Row × List Item)
  | .row r :: rest => table (r :: rev) rest
  | .stop :: rest => some (rev.reverse,rest)
  | _ => none

def ending : List Item → Option Effect
  | .loop true :: .receiver :: .defineFlag :: .object :: .valueOf ::
      .flag false :: .mark :: .update assigned :: .returnIndex :: .part .close ::
      .stopObject :: .sticky :: .required :: .flag true :: .cursor stickyEnd ::
      .global :: .invoke :: .flag false :: .checkResult ::
      .otherwise :: .invoke :: .flag true :: .cursor plainEnd ::
      .part .close :: .part .close :: .part .close :: .part .close :: [] =>
    some ⟨assigned,stickyEnd,plainEnd⟩
  | _ => none

def loops : List Item → Option Effect
  | .methods :: .constructors ::
    .loop true :: .receiver :: .assign :: .invoke :: .checkResult :: .part .close ::
    .loop false :: .receiver :: .lock :: .test :: .required :: .otherwise ::
      .invoke :: .part .close :: .checkOriginal :: .part .close :: rest => ending rest
  | _ => none

def bodyPlan : List Item → Option Program
  | .table :: rest => do
    let (rows,tail) ← table [] rest
    guard (0 < rows.length ∧ rows.length < 2^32)
    return ⟨rows,← loops tail⟩
  | _ => none

def compact (items : List Item) := items.filter fun i => match i with
  | .trivia => false
  | _ => true

def produced (items : List Item) : Option Program :=
  (consume view (declaration true) (compact items)).bind bodyPlan

theorem class_body (ok : produced items = some p) :
    ∃ tail, RegExpDuck.Headed view (declaration true) (compact items) tail ∧
      bodyPlan tail = some p := by
  obtain ⟨tail,head,rest⟩ := Assign.bind_some_iff.mp ok
  exact ⟨tail,RegExpDuck.headed head,rest⟩

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

end JsProof.Test262.RegExpDuckApply
