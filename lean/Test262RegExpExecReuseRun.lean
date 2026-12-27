import Test262RegExpExecCapture

/-! A finite sequence of requests reuses the same getter, matcher,
function and generator. The expected lastIndex, identity and completion
flag are consumed only after next and the actual lastIndex read. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpExecReuse
open Objects
open Values (Text Datum)
open StringScripts (World getter)
open RegExpActions
open RegExpWord (matcherId)
open RegExpExec (Phase lastKey)

structure Row where
  index : Datum
  identity : Bool
  done : Bool
  deriving Lean.ToExpr

structure Program where
  input : Input
  saved : String
  converted : Text
  rows : List Row
  deriving Lean.ToExpr

def Row.expected (x : Row) (p : Plan) : Option ObjectId :=
  if x.identity then some p.capture.result else none

theorem preserved_read (ok : Read getter h receiver desc (.normal v,t)) : t = h := by
  cases ok <;> rfl

theorem preserved (ok : StringMutation.read h i k = some (v,t)) : t = h := by
  obtain ⟨_,_,read⟩ := StringMutation.read_iff.mp ok
  exact preserved_read read

def confirm (p : Plan) (x : Row) (r : Reply) : Option Unit := do
  let .object i ← captured p.capture r.heap | none
  guard (i = matcherId)
  let (.primitive d,_) ← StringMutation.read r.heap i lastKey | none
  guard (Harness.same d x.index && r.check (x.expected p) x.done)

structure Checked (p : Plan) (x : Row) (r : Reply) : Prop where
  matcher : captured p.capture r.heap = some (.object matcherId)
  reads : ∃ d, Get getter r.heap matcherId lastKey (.object matcherId) 3
      (.normal (.primitive d),r.heap) ∧ Harness.same d x.index = true
  identity : Observed r (x.expected p) x.done

theorem confirmed (step : Returned op input phase h r) (ok : confirm p x r = some u) :
    Checked p x r := by
  obtain ⟨v,found,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive | symbol => cases rest
  | object i =>
    obtain ⟨_,eq,rest⟩ := Assign.bind_some_iff.mp rest
    have same : i = matcherId := by
      by_cases yes : i = matcherId
      · exact yes
      · simp only [guard,yes,ite_false] at eq;cases eq
    subst i
    obtain ⟨⟨v,t⟩,read,rest⟩ := Assign.bind_some_iff.mp rest
    have frame := preserved read
    subst t
    cases v with
    | object | symbol => cases rest
    | primitive d =>
      have yes : (Harness.same d x.index && r.check (x.expected p) x.done) = true := by
        by_cases yes : (Harness.same d x.index && r.check (x.expected p) x.done) = true
        · exact yes
        · simp only [guard,yes] at rest;cases rest
      obtain ⟨index,valid⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨found,⟨d,StringMutation.read_iff.mp read,index⟩,step.observed valid⟩

structure Stream where
  input : Input
  source : Plan
  text : Text
  handler : Handler Capture

def Stream.request (q : Stream) := ops q.source q.text q.handler

def run (q : Stream) : Phase → World → List Row → Option World
  | _,h,[] => some h
  | phase,h,x :: xs => do
    let r ← RegExpActions.next q.request q.input phase h
    confirm q.source x r
    run q r.phase r.heap xs

inductive Trace (q : Stream) : Phase → World → List Row → World → Prop where
  | nil : Trace q phase h [] h
  | cons : Returned q.request q.input phase h r → Checked q.source x r →
      Trace q r.phase r.heap xs t → Trace q phase h (x :: xs) t

theorem traced (ok : run q phase h xs = some t) : Trace q phase h xs t := by
  induction xs generalizing phase h with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨r,step,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,seen,tail⟩ := Assign.bind_some_iff.mp rest
    exact .cons (returned step) (confirmed (returned step) seen) (ih tail)

def execute (p : Program) : Option World := do
  let plan := prepare p.input p.saved
  let handler ← install plan.source (.callback plan.capture)
  run ⟨p.input,plan,p.converted,handler⟩ .active handler.realm.heap p.rows

def check (p : Program) :=
  (Strings.allowed p.input.subject && Strings.allowed p.converted) && (execute p).isSome

def Verified (p : Program) :=
  let plan := prepare p.input p.saved
  Created p.input ∧ Text.Representable p.converted ∧ ∃ handler t,
    Installed plan.source (.callback plan.capture) handler ∧
    Trace ⟨p.input,plan,p.converted,handler⟩ .active handler.realm.heap p.rows t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨both,ran⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨input,text⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨created input,Strings.allowed_iff.mp text,?_⟩
  cases hit : execute p with
  | none => rw [hit] at ran;cases ran
  | some t =>
    unfold execute at hit
    generalize prepare p.input p.saved = plan at hit
    obtain ⟨handler,set,rest⟩ := Assign.bind_some_iff.mp hit
    exact ⟨handler,t,installed set,traced rest⟩

end JsProof.Test262.RegExpExecReuse
