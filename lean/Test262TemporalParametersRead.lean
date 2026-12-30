import Test262TemporalParametersReadTerms

/-!
Verify the helper name, the constructor family and every use
of the saved receiver. Admit only the two additional projections
on the same binding and consume the complete Script.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParameters
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalLex (Reader take word string family endTest)

namespace Parser

def object (id : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
    .word id,.comma,.str (ascii "object")] ts
  endTest t

def calendar (id : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word id,.dot,
    .word "calendarId",.comma,.str (ascii "iso8601")] ts
  endTest t

def row (s : Seed) (ts : Tokens) : Option ((Helper × Row) × Tokens) := do
  if let some (id,t) := binding ts then
    let ((f,args),t) ← create s t
    let t ← take [.semi] t
    let typeof := object id t
    let (h,t) ← helper (typeof.getD t)
    guard (h.family = f)
    let ((xs,ref),t) ← fields h s (← take [.word id] t)
    let cal := calendar id t
    return ((h,⟨some id,args,xs,ref,typeof.isSome,cal.isSome⟩),cal.getD t)
  let (h,t) ← helper ts
  let ((f,args),t) ← create s t
  guard (h.family = f)
  let ((xs,ref),t) ← fields h s t
  return ((h,⟨none,args,xs,ref,false,false⟩),t)

def rest (s : Seed) (h : Helper) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ((h',x),t) ← row s ts
    guard (h = h')
    return x::(← rest s h n t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← Parser.seed ts
  let ((h,x),t) ← Parser.row s t
  return ⟨h,s,x::(← Parser.rest s h 12 t)⟩

end JsProof.Test262.TemporalParameters
