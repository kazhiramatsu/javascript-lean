import Test262FunctionNameForLex

/-! A single substitution site. Retain the raw template and prove that the expanded Script replaces exactly its one expression slot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameFor
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)

structure Template where
  before : Text
  after : Text
  deriving Repr, Lean.ToExpr

def placeholder : Text := [36,123,101,120,112,114,125]

def after? : Text → Option Text
  | 123::101::120::112::114::125::rest =>
    if rest.all (fun w => decide (w ≠ 36)) then some rest else none
  | _ => none

def cut : Text → Option Template
  | [] => none
  | c::cs =>
    if c = 36 then (after? cs).map (fun rest => ⟨[],rest⟩)
    else (cut cs).map (fun t => ⟨c::t.before,t.after⟩)

def Template.expand (t : Template) (e : Text) : Text := t.before ++ (e ++ t.after)

theorem located {s t} (ok : cut s = some t) :
    s = t.expand placeholder := by
  induction s generalizing t with
  | nil => cases ok
  | cons c cs ih =>
    rw [cut] at ok
    split at ok
    next yes =>
      cases yes
      obtain ⟨rest,hit,eq⟩ := Assign.map_some ok
      cases eq
      unfold after? at hit
      split at hit
      · split at hit <;> cases hit
        rfl
      · cases hit
    next =>
      obtain ⟨t,hit,eq⟩ := Assign.map_some ok
      cases eq
      exact congrArg (List.cons c) (ih hit)

def source (s e : Text) : Option Text := do
  let t ← cut s
  let out := t.expand e
  guard (out.length ≤ 2048)
  return out

theorem substituted {s e out} (ok : source s e = some out) :
    ∃ t, cut s = some t ∧ s = t.expand placeholder ∧ out = t.expand e := by
  obtain ⟨t,found,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp more
  cases done
  exact ⟨t,found,located found,rfl⟩

end JsProof.Test262.FunctionNameFor
