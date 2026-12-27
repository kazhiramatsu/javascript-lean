import Test262DynamicStreamsSyntax

/-!
Read the consumers as complete Scripts. Connect every next request to its receiver and each awaited result to the exact corresponding variable. The paired client checks the two queues separately and resets the previous catch value. A catch parameter cannot shadow the destination. The asyncTest helper has a separate form and its identifier cannot be captured.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicStreams
open Values
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take)
open DynamicReuse.Read (message)

structure Tickets where
  first : String
  second : String
  finalName : String
  deriving Repr

def Tickets.names (s : Tickets) := [s.first,s.second,s.finalName]

def create (f : String) (ts : Tokens) : Option (String × Tokens) := do
  let (it,t) ← binding (← take [.word "var"] ts)
  return (it,← take [.eq,.word f,.lp,.rp,.semi] t)

def issueNext (it : String) (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← binding (← take [.word "var"] ts)
  return (x,← take [.eq,.word it,.dot,.word "next",.lp,.rp,.semi] t)

def requests (it : String) (ts : Tokens) : Option (Tickets × Tokens) := do
  let (a,t) ← issueNext it ts
  let (b,t) ← issueNext it t
  let (c,t) ← issueNext it t
  return (⟨a,b,c⟩,t)

def inspectValue (property : Bool) (x : String) (ts : Tokens) : Option (Datum × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.lp,.word "await",.word x,.rp,
    .dot,.word "value"] ts
  let t ← if property then take [.dot,.word "x"] t else pure t
  let (d,t) ← ModuleAsync.Read.literal (← take [.comma] t)
  return (d,← message t)

def catches (x varName : String) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "try",.lc,.word "await",.word x,.semi,.rc,.word "catch",.lp] ts
  let (aliasName,t) ← binding t
  guard (varName != aliasName)
  checkFailure varName (← take [.rp,.lc,.word varName,.eq,.word aliasName,.semi,.rc] t)

def assertions (property : Bool) (ids : Tickets) (previous : Option String) (ts : Tokens) :
    Option (Results × String × Tokens) := do
  let (x,t) ← inspectValue property ids.first ts
  let (y,t) ← inspectValue property ids.second t
  let (variableName,t) ← match previous with
    | none => do
      let (v,t) ← binding (← take [.word "var"] t)
      pure (v,← take [.semi] t)
    | some v => do pure (v,← take [.word v,.eq,.word "null",.semi] t)
  let (z,t) ← catches ids.finalName variableName t
  return (⟨x,y,z⟩,variableName,t)

def asyncHelper (f : String) (ts : Tokens) : Option Unit := do
  let [] ← take [.rc,.word "asyncTest",.lp,.word f,.rp,.semi] ts | none
  pure ()

def single (ts : Tokens) : Option Program := do
  let (generator,paths,t) ← loopProducer ts
  let (it,t) ← create generator t
  let (f,t) ← header false t
  let (ids,t) ← requests it t
  let (values,err,t) ← assertions false ids none t
  guard (Modules.distinct ([generator,it,f,err] ++ ids.names))
  asyncHelper f t
  return {paths,values}

def dual (ts : Tokens) : Option Program := do
  let (g,paths,t) ← sequence false ts
  let (h,otherPaths,t) ← sequence true t
  guard (paths = otherPaths)
  let (x,t) ← create g t
  let (y,t) ← create h t
  let (f,t) ← header false t
  let (first,t) ← requests x t
  let (second,t) ← requests y t
  let (values,err,t) ← assertions true first none t
  let (other,_,t) ← assertions true second (some err) t
  guard (Modules.distinct ([g,h,x,y,f,err] ++ first.names ++ second.names))
  asyncHelper f t
  return {paths,values,other := some other}

def parse : Form → Tokens → Option Program
  | .loop => direct
  | .generator => single
  | .paired => dual

def readSource (strict : Bool) (f : Form) (source : String) : Option Program := do
  parse f (← Runtime.tokenize strict source)

theorem decoded {strict f source p} (ok : readSource strict f source = some p) :
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧ parse f ts = some p := by
  obtain ⟨ts,scan,read⟩ := Objects.Assign.bind_some_iff.mp ok
  exact ⟨ts,Runtime.tokenize_sound scan,read⟩

theorem both {f source p} (ok : readSource false f source = some p) :
    ∀ strict, readSource strict f source = some p := by
  intro strict
  cases strict with
  | false => exact ok
  | true => unfold readSource; rw [Runtime.tokenize_strict]; exact ok

end JsProof.Test262.DynamicStreams
