import Test262ClassStampParse
import Test262ClassStampObserve

/-!
A closed Script profile for construction and private element installation.
Successful observation of a callback exception requires the exact abrupt
completion, not a parser failure or resource exhaustion. Both branches
continue in the resulting heap.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Stamp
open Values Objects

inductive Event where
  | effect
  | same (value : Datum)
  | own
  | caught (kind : ErrorKind)
  | log (keys : List Text)
  deriving Repr, DecidableEq

def step (p : Program) (w : World) : Cmd → Option (Event × World)
  | .emptyObject name => some (.effect,w.emptyObject name)
  | .wrap name target => do return (.effect,← w.wrap name target)
  | .make name q => do
    let (.normal id,after) ← construct p.decls w q | none
    return (.effect,after.maybeBind name id)
  | .assign target key v => do return (.effect,← w.assign target key v)
  | .save name q => do
    let (.normal v,after) ← q.invoke w | none
    return (.effect,after.save name v)
  | .same expr expected => do
    let (v,after) ← expr.read p.setup w
    if Harness.same v expected then return (.same v,after)
    else none
  | .owns target key =>
    if ownCheck w.heap target true key = some true then some (.own,w) else none
  | .catches kind t => do
    let (status,after) ← t.run p.decls w
    if kind.accepts after status then return (.caught kind,after)
    else none
  | .log keys =>
    if logMatches w keys then some (.log w.log,w) else none

inductive Passed (p : Program) (w : World) : Cmd → Event → World → Prop where
  | emptyObject : Passed p w (.emptyObject name) .effect (w.emptyObject name)
  | wrap : w.wrap name target = some after → Passed p w (.wrap name target) .effect after
  | make {id : ObjectId} : Constructed p.decls w q (.normal id,after) →
      Passed p w (.make name q) .effect (after.maybeBind name id)
  | assign : Assigned w target key v after →
      Passed p w (.assign target key v) .effect after
  | save : Call.invoke q w = some (.normal v,after) →
      Passed p w (.save name q) .effect (after.save name v)
  | same : Expr.read p.setup w expr = some (d,after) →
      Passed p w (.same expr d) (.same d) after
  | owns : ownCheck w.heap target true key = some true →
      Passed p w (.owns target key) .own w
  | caught : Tried p.decls w t status after → ErrorKind.Caught kind after status →
      Passed p w (.catches kind t) (.caught kind) after
  | log : Passed p w (.log w.log) (.log w.log) w

theorem passed {p w c evt next} (ok : step p w c = some (evt,next)) :
    Passed p w c evt next := by
  cases c with
  | emptyObject _ => cases ok; exact .emptyObject
  | wrap name target =>
    rw [step] at ok
    obtain ⟨after,wrapped,ok⟩ := splitBind ok
    cases ok
    exact .wrap wrapped
  | make name q =>
    rw [step] at ok
    obtain ⟨⟨out,after⟩,ran,ok⟩ := splitBind ok
    cases out with
    | normal _ => cases ok; exact .make (constructed ran)
    | _ => cases ok
  | assign target key value =>
    rw [step] at ok
    obtain ⟨after,written,ok⟩ := splitBind ok
    cases ok
    exact .assign (assigned written)
  | save name q =>
    rw [step] at ok
    obtain ⟨⟨out,after⟩,ran,ok⟩ := splitBind ok
    cases out with
    | normal _ => cases ok; exact .save ran
    | _ => cases ok
  | same expr expected =>
    rw [step] at ok
    obtain ⟨⟨v,after⟩,ran,ok⟩ := splitBind ok
    change (if Harness.same v expected then some (Event.same v,after)
      else none) = some (evt,next) at ok
    split at ok
    · rename_i yes
      cases (Harness.same_iff _ _).mp yes
      cases ok
      exact .same ran
    · cases ok
  | owns target key =>
    rw [step] at ok
    split at ok
    · rename_i yes
      cases ok
      exact .owns yes
    · cases ok
  | catches kind t =>
    rw [step] at ok
    obtain ⟨⟨out,after⟩,ran,ok⟩ := splitBind ok
    change (if kind.accepts after out then some (Event.caught kind,after)
      else none) = some (evt,next) at ok
    split at ok
    · rename_i yes
      cases ok
      exact .caught (tried ran) ((ErrorKind.accepts_iff _ _ _).mp yes)
    · cases ok
  | log keys =>
    rw [step] at ok
    split at ok
    · rename_i yes
      cases (logMatches_iff _ _).mp yes
      cases ok
      exact .log
    · cases ok

def execute (p : Program) (w : World) : List Cmd → Option (List Event × World)
  | [] => some ([],w)
  | c :: rest => do
    let (event,next) ← step p w c
    let (tail,final) ← execute p next rest
    return (event :: tail,final)

inductive Completes (p : Program) : World → List Cmd → List Event → World → Prop where
  | done : Completes p w [] [] w
  | next : Passed p w c event after → Completes p after rest tail final →
      Completes p w (c :: rest) (event :: tail) final

theorem completed {p w cs events final} (ok : execute p w cs = some (events,final)) :
    Completes p w cs events final := by
  induction cs generalizing w events with
  | nil => cases ok; exact .done
  | cons c rest ih =>
    rw [execute] at ok
    obtain ⟨⟨evt,next⟩,first,ok⟩ := splitBind ok
    obtain ⟨⟨tail,after⟩,more,ok⟩ := splitBind ok
    cases ok
    exact .next (passed first) (ih more)

theorem Completes.at_cmd {p w pre c post events final}
    (run : Completes p w (pre ++ c :: post) events final) :
    ∃ before first evt after last, Completes p w pre first before ∧
      Passed p before c evt after ∧ Completes p after post last final ∧
      events = first ++ evt :: last := by
  induction pre generalizing w events with
  | nil =>
    cases run with
    | next check rest => exact ⟨_,[],_,_,_,.done,check,rest,rfl⟩
  | cons a pre ih =>
    rw [List.cons_append] at run
    cases run with
    | next start rest =>
      obtain ⟨before,first,evt,after,last,left,check,right,order⟩ := ih rest
      cases order
      exact ⟨_,_ :: first,_,_,_,.next start left,check,right,rfl⟩

theorem Completes.at_throws {p w pre kind t post events final}
    (run : Completes p w (pre ++ .catches kind t :: post) events final) :
    ∃ before first status after last, Completes p w pre first before ∧
      Tried p.decls before t status after ∧ ErrorKind.Caught kind after status ∧
      status ≠ .normal () ∧ Completes p after post last final ∧
      events = first ++ .caught kind :: last := by
  obtain ⟨_,_,_,_,_,left,step,right,order⟩ := run.at_cmd
  cases step with
  | caught ran yes => exact ⟨_,_,_,_,_,left,ran,yes,yes.abrupt,right,order⟩

theorem Completes.at_log {p w pre keys post events final}
    (run : Completes p w (pre ++ .log keys :: post) events final) :
    ∃ atCheck first last, Completes p w pre first atCheck ∧
      atCheck.log = keys ∧ Completes p atCheck post last final ∧
      events = first ++ .log keys :: last := by
  obtain ⟨_,_,_,_,_,left,step,right,order⟩ := run.at_cmd
  cases step with
  | log => exact ⟨_,_,_,left,rfl,right,order⟩

def Program.run (p : Program) : Option (List Event × World) := do
  let init := World.init p.setup
  let heap ← introduceAll init.heap p.decls
  execute p {init with heap} p.cmds

def Program.check (p : Program) (logs : Bool) : Bool :=
  p.logs == logs && p.run.isSome

def Program.success (p : Program) : Prop :=
  let init := World.init p.setup
  ∃ heap events final, Declared init.heap p.decls heap ∧
    Completes p {init with heap} p.cmds events final

theorem Program.sound {p : Program} {logs} (ok : p.check logs = true) :
    p.logs = logs ∧ p.success := by
  rw [check,Bool.and_eq_true,beq_iff_eq] at ok
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok.2
  | some out =>
    rcases out with ⟨events,final⟩
    rw [run] at ran
    obtain ⟨h,start,done⟩ := splitBind ran
    exact ⟨ok.1,h,events,final,declared start,completed done⟩

def Pass (logs strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.valid = true ∧ p.logs = logs ∧ p.success

theorem pass (logs : Bool) {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check logs = true) (strict : Bool) : Pass logs strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,(parsed read).2,Program.sound ok⟩
end JsProof.Test262.Classes.Stamp
