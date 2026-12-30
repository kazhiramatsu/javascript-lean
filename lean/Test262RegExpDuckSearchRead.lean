import Test262RegExpDuckSearchSyntax

/-! Phase two requires every production of all four loops. The spread
order determines the order of basic and identity observations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuckSearch
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpDuck (Instance construct Constructed constructed advances Advances advances_read
  Completed completed finished dispatch searchPaths)
open RegExpExecMatrix (setup Prepared prepared)
open RegExpMatchReject (put written)
open RegExpDuck (Header declaration consume)

def view : Item → Option Header
  | .part h => some h
  | _ => none

def table (rev : List Row) : List Item → Option (List Row × List Item)
  | .row r :: rest => table (r :: rev) rest
  | .stop :: rest => some (rev.reverse,rest)
  | _ => none

def closing : List Item → Bool
  | [.loop "testCases",.newReceiver true,.poison,.valueOf,.fail,.part .close,
     .stopObject,.assign true,.invoke,.check true,.part .close,.part .close] => true
  | _ => false

def loops : List Item → Bool
  | .append :: .constructors ::
    .loop "testCases" :: .newReceiver false :: .assign false :: .invoke ::
      .check false :: .part .close ::
    .loop "testCasesNotPositiveZero" :: .newReceiver false :: .lock :: .required ::
      .check false :: .part .close ::
    .loop "testCasesPositiveZero" :: .newReceiver false :: .lock :: .test ::
      .required :: .otherwise :: .invoke :: .part .close ::
      .check false :: .part .close :: rest => closing rest
  | _ => false

def bodyPlan : List Item → Option Program
  | .table "testCasesNotPositiveZero" :: rest => do
    let (a,.table "testCasesPositiveZero" :: ys) ← table [] rest | none
    let (b,tail) ← table [] ys
    if 0 < a.length ∧ 0 < b.length ∧ a.length + b.length < 2^32 ∧ loops tail = true then
      return ⟨a,b⟩
    else none
  | _ => none

def compact (items : List Item) := items.filter fun i => match i with
  | .trivia => false
  | _ => true

def produced (items : List Item) : Option Program :=
  (consume view (declaration false) (compact items)).bind bodyPlan

theorem class_body (ok : produced items = some p) :
    ∃ tail, RegExpDuck.Headed view (declaration false) (compact items) tail ∧
      bodyPlan tail = some p := by
  obtain ⟨tail,head,rest⟩ := Assign.bind_some_iff.mp ok
  exact ⟨tail,RegExpDuck.headed head,rest⟩

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

end JsProof.Test262.RegExpDuckSearch
