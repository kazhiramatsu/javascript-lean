import Test262StringCaseChecks
import Test262StringFallbackOrder

/-! Each call resolves the member again on the current receiver.
The spelling of the expected result does not choose the conversion
path. A successful inspection witnesses both concrete method calls.
The observed final heap is the one left by that very conversion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCaseFallback
open Objects
open StringScripts (State World)
open StringCaseLegacy (site initial)
open StringSplitOrder (Methods Entries ops)
open StringFallbackOrder (Fallback)
open Values (Text)

inductive Goal where
  | value (text : Text) (length : Nat)
  | caught (result binder : String) (message : Text)
  deriving Lean.ToExpr

structure Program where
  name : String
  fields : Entries
  direction : Strings.Casing.Direction
  goal : Goal
  deriving Lean.ToExpr

def Program.start (p : Program) : World :=
  match p.goal with
  | .value _ _ => initial
  | .caught result _ _ => StringCalls.remember result .undef initial

def Program.prepare (p : Program) : Option (World × Methods) := do
  let (v,t,ms) ← StringSplitOrder.load p.start [] (.object p.fields)
  let u ← StringMethodLoan.transfer (site p.direction) (StringCalls.remember p.name v t)
    (.binding p.name)
  return (u,ms)

def Prepared (p : Program) (h : World) (ms : Methods) :=
  ∃ v t, StringSplitOrder.Loaded p.start [] (.object p.fields) v t ms ∧
    StringMethodLoan.Transferred (site p.direction)
      (StringCalls.remember p.name v t) (.binding p.name) h

theorem prepared {p : Program} (hit : p.prepare = some (h,ms)) : Prepared p h ms := by
  obtain ⟨⟨v,t,fs⟩,allocate,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨u,set,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨v,t,StringSplitOrder.loaded allocate,StringMethodLoan.transferred set⟩

def invoke (p : Program) (ms : Methods) (h : World) :
    Option (Except Strings.Entrance.Failure Text × World) := do
  let .object i ← h.extra.read p.name | none
  let m := site p.direction
  let (.normal fn,t) ← m.lookup h (.object i) | none
  if fn = m.value then
    let _ ← StringFallbackOrder.inspect ms t i
    Strings.Casing.run p.direction (ops ms) t (.object i)
  else none

def Entered (p : Program) (h : World) (i : ObjectId) (t : World) :=
  h.extra.read p.name = some (.object i) ∧
  StringMethodLoan.Resolved (site p.direction) h (.object i) t

theorem entered (ok : invoke p ms h = some answer) :
    ∃ i t out, Entered p h i t ∧ Fallback ms t i out ∧
      Strings.Casing.run p.direction (ops ms) t (.object i) = some answer := by
  obtain ⟨value,found,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next i =>
    obtain ⟨read,look,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next fn t =>
      split at rest
      next eq =>
        subst fn
        obtain ⟨out,ordered,done⟩ := Assign.bind_some_iff.mp rest
        exact ⟨i,t,out,⟨found,StringMethodLoan.resolved look⟩,
          StringFallbackOrder.inspected ordered,done⟩
      next => cases rest
    next => cases rest
  next => cases rest

theorem same_heap {ms : Methods} {h t : World} {i : ObjectId}
    (sequence : Fallback ms h i out)
    (cast : Strings.Coerced (ops ms) h (.object i) .string (ops ms).codec.asText (r,t)) :
    out.2 = t := by
  cases cast with
  | typeError converted | thrown converted | value converted _ =>
    exact congrArg Prod.snd (Conversion.Exotic.Converts.unique sequence.converts converted)

def Returned (p : Program) (ms : Methods) (h : World) (s : Text) (t : World) :=
  ∃ i u out, Entered p h i u ∧ Fallback ms u i out ∧ out.2 = t ∧
    Strings.Casing.Normal p.direction (ops ms) u (.object i) s t

def Threw (p : Program) (ms : Methods) (h : World) (s : Text) (t : World) :=
  ∃ i u out, Entered p h i u ∧ Fallback ms u i out ∧ out.2 = t ∧
    StringCaseChecks.Thrown (ops ms) u (.object i) s t

theorem returned (ok : invoke p ms h = some (.ok s,t)) : Returned p ms h s t := by
  obtain ⟨i,u,out,entry,history,run⟩ := entered ok
  have ready := Strings.Casing.normal_iff.mp run
  refine ⟨i,u,out,entry,history,?_,ready⟩
  obtain ⟨_,_,cast,_⟩ := ready
  exact same_heap history cast

theorem threw (ok : invoke p ms h = some (.error (.thrown (.primitive (.text s))),t)) :
    Threw p ms h s t := by
  obtain ⟨i,u,out,entry,history,run⟩ := entered ok
  have raised := StringCaseChecks.thrown run
  exact ⟨i,u,out,entry,history,same_heap history raised.2,raised⟩

end JsProof.Test262.StringCaseFallback
