import Test262ClassPrivateEvalEarlyRead

/-!
The first class installs a primitive-valued private slot or a
method/accessor. Its direct eval can access that slot from a field or
a public method. The second class supplies the receiver for a call via
Function.prototype.call. Its private member can also be a sentinel
throwing Test262Error. The called spelling is kept separately.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateEval
open Values Objects

namespace Read

def sentinel (ts : Tokens) : Option (Fresh.Item × Tokens) := do
  let mark := eat (.word "static") ts
  let ((label,true,kind),rest) ← Fresh.Read.head (mark.getD ts) | none
  guard (label != "constructor")
  let (params,rest) ← Fresh.Read.parameters rest
  guard ((kind != .getter || params.isEmpty) && (kind != .setter || params.length == 1))
  let rest ← take [.lc,.word "throw"] rest
  let rest ← take [.word "new",.word "Test262Error",.lp] (← noLine rest)
  let rest := match rest with
    | ⟨.text _,_⟩::tail => tail
    | _ => rest
  let rest ← terminate (← eat .rp rest)
  return (⟨label,mark.isSome,true,kind,params.length,.harness⟩,← eat .rc rest)

def slotOK (sentinel : Bool) (item : Fresh.Item) : Bool :=
  item.hidden && match item.body with
  | .constant _ | .save _ => true
  | .harness => sentinel
  | _ => false

def openClass (second : Bool) (ts : Tokens) : Option (String × Fresh.Item × Tokens) := do
  let (name,rest) ← cls (← eat (.word "class") ts)
  let rest ← eat .lc rest
  let (item,rest) ← Fresh.Read.item none rest <|> sentinel rest
  guard (slotOK second item)
  return (name,item,(eat .semi rest).getD rest)

def instanceName (classId : String) (ts : Tokens) : Option (String × Tokens) := do
  let (x,tail) ← param (← eat (.word "let") ts)
  let tail ← take [.assign,.word "new",.word classId,.lp,.rp] tail
  return (x,← terminate tail)

def newValue (st : Bool) (classId : String) (ts : Tokens) : Option (String × Tokens) :=
  if st then some (classId,ts) else instanceName classId ts

def initializer (ts : Tokens) : Option (Code × Option String × Tokens) := do
  if let some rest := eat .lp ts then
    let (code,rest) ← access [] rest
    let (name,rest) ← key (← take [.comma,.word "this",.dot] rest)
    return (code,some name,← eat .rp rest)
  let (code,rest) ← access [] ts
  return (code,none,rest)

def field (cls : String) (item : Fresh.Item) (name : String) (ts : Tokens) :
    Option Initializer := do
  let (code,extra,rest) ← initializer ts
  let (x,rest) ← instanceName cls (← cleanEnd (← terminate rest))
  let rest ← take [.word x,.dot,.word name] (← compareStart rest)
  let (expect,[]) ← finishComparison rest | none
  return ⟨item,code,extra,name,expect⟩

def invocation (x name : String) (ts : Tokens) : Option (List Datum × Tokens) := do
  let ts ← take [.word x,.dot,.word name,.lp] ts
  if let some rest := eat .rp ts then return ([],rest)
  let (value,tail) ← literal ts
  return ([value],← eat .rp tail)

def positive (x name : String) (ts : Tokens) :
    Option (List Datum × Option String × Datum × Tokens) := do
  if let some rest := compareStart ts then
    let (args,rest) ← invocation x name rest
    let (expect,rest) ← finishComparison rest
    return (args,none,expect,rest)
  let (args,rest) ← invocation x name ts
  let rest ← compareStart (← terminate rest)
  let (property,tail) ← key (← take [.word x,.dot] rest)
  let (expect,tail) ← finishComparison tail
  return (args,some property,expect,tail)

def negative (x y : String) (ts : Tokens) : Option String := do
  let rest ← throws "TypeError" ts
  let (label,rest) ← key (← take [.word x,.dot] rest)
  let rest ← take [.dot,.word "call",.lp,.word y,.rp] rest
  let [] ← throwEnd (← terminate rest) | none
  return label

def method (first : String) (item : Fresh.Item) (name : String) (ts : Tokens) :
    Option Method := do
  let (params,rest) ← Fresh.Read.parameters ts
  guard (params.length ≤ 1)
  let rest ← eat .lc rest
  let returning := eat (.word "return") rest
  let rest ← if let some xs := returning then noLine xs else some rest
  let (code,rest) ← access params rest
  let rest ← eat .rc (← terminate rest)
  let (second,other,rest) ← openClass true (← cleanEnd rest)
  guard (first != second && item.isStatic == other.isStatic)
  let (x,rest) ← newValue item.isStatic first (← cleanEnd rest)
  let (args,extra,expect,rest) ← positive x name rest
  let (y,rest) ← newValue item.isStatic second rest
  guard (x != y)
  let called ← negative x y rest
  return ⟨item,code,name,params,returning.isSome,other,args,extra,expect,called⟩

def runtime (ts : Tokens) : Option Program := do
  let (first,item,rest) ← openClass false ts
  let st := eat (.word "static") rest
  let (name,rest) ← key (st.getD rest)
  guard (item.isStatic == st.isSome)
  if let some tail := eat .assign rest then
    guard (!item.isStatic)
    return .field (← field first item name tail)
  return .method (← method first item name rest)

def raw (ts : Tokens) : Option Program :=
  if (eat (.word "var") ts).isSome then (early ts).map Program.early else runtime ts

end Read

def Program.code : Program → Code
  | .early p => p.code
  | .field p => p.code
  | .method p => p.code

def Program.marker : Program → Option String
  | .early p => some p.marker
  | _ => none

def Program.params : Program → List String
  | .method p => p.params
  | _ => []

def parse (ts : Tokens) : Option Program := do
  let p ← Read.raw ts
  if Read.inner p.marker p.params p.code.text = some p.code then some p else none

theorem parsed {ts p} (ok : parse ts = some p) :
    Read.raw ts = some p ∧ Read.inner p.marker p.params p.code.text = some p.code := by
  rw [parse] at ok
  obtain ⟨prog,start,ok⟩ := splitBind ok
  change (if Read.inner prog.marker prog.params prog.code.text = some prog.code then
    some prog else none) = some p at ok
  split at ok
  · rename_i hold
    cases ok
    exact ⟨start,hold⟩
  · cases ok
end JsProof.Test262.Classes.PrivateEval
