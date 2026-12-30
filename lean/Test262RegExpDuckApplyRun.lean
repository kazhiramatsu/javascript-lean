import Test262RegExpDuckApplyBranch

/-! The heap after completion supplies both observations. In the
callback case the body must see false at entry and set the marker
to true before the potentially failing cursor write. -/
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
open RegExpExecMatrix (boolean marked)
open RegExpClosures (localVar)

def observe (x : Instance) (o : Observation) : Lookup :=
  ⟨x.id,lastKey,.primitive (.number o.cursor)⟩

def logged (h : World) : Option Bool → Bool
  | none => true
  | some b => decide (localVar h "called" = some (boolean b))

def Logged (h : World) : Option Bool → Prop
  | none => True
  | some b => marked h b

theorem measured (ok : logged h b = true) : Logged h b := by
  cases b with
  | none => trivial
  | some v =>
    change localVar h "called" = some (boolean v)
    exact of_decide_eq_true ok

def finish (x : Instance) (hook : Option Hook) (m : Method) (h : World)
    (s : Text) (o : Observation) : Option World := do
  if o.throws = true → RegExpStrictReset.kind.check h = true then
    let out ← arguments x hook m h s
    let t ← completed o.throws out
    if logged t o.called && (observe x o).check t then some t else none
  else none

def Finished (x : Instance) (hook : Option Hook) (m : Method) (h : World)
    (s : Text) (o : Observation) (t : World) :=
  (o.throws = true → RegExpStrictReset.kind.Read h) ∧
  ∃ out, Applied x hook m h s out ∧ Completed o.throws out t ∧
    Logged t o.called ∧ (observe x o).Read t

theorem final_state (ok : finish x hook m h s o = some t) : Finished x hook m h s o t := by
  unfold finish at ok
  split at ok
  next yes =>
    obtain ⟨out,appliedNow,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨u,complete,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next good =>
      cases done
      obtain ⟨seen,read⟩ := Bool.and_eq_true_iff.mp good
      exact ⟨fun bad => Lookup.read (yes bad),out,applied appliedNow,finished complete,
        measured seen,Lookup.read read⟩
    next => cases done
  next => cases ok

def execute (m : Method) (duck : Bool) (q : Scenario) (r : Row) := do
  let x ← construct true duck r.request
  let (hook,h) ← setup x.id r.cursor.value x.heap (mode q)
  let (o,u) ← branch r x h q
  finish x hook m u r.input o

def Executed (m : Method) (duck : Bool) (q : Scenario) (r : Row) (t : World) :=
  ∃ x hook h o u, Constructed true r.request duck x ∧
    Prepared x.id r.cursor.value x.heap (mode q) hook h ∧ Branch r x h q o u ∧
    Finished x hook m u r.input o t

theorem executed (ok : execute m duck q r = some t) : Executed m duck q r t := by
  obtain ⟨x,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨hook,h⟩,setup,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨o,u⟩,pick,ran⟩ := Assign.bind_some_iff.mp rest
  exact ⟨x,hook,h,o,u,constructed made,prepared setup,observed pick,final_state ran⟩

def accepts (m : Method) (duck : Bool) (q : Scenario) (r : Row) := (execute m duck q r).isSome

theorem accepted (ok : accepts m duck q r = true) : ∃ t, Executed m duck q r t := by
  unfold accepts at ok
  cases done : execute m duck q r with
  | none => rw [done] at ok; cases ok
  | some t => exact ⟨t,executed done⟩

end JsProof.Test262.RegExpDuckApply
