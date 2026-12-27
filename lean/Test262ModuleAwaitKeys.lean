import Test262ModuleAwaitKeysRun
import Test262ModuleLink
import Test262ModuleAsyncEval

/-!
A single explicitly selected Module, with no imports or exports. The
only outer statement is a try/catch followed by $DONE(). Normal execution
skips the handler. A final mismatch takes the handler and reports the
very same assertion failure before the final no-argument call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleAwaitKeys

open Values Objects Classes.WithComputed
open ModuleAwait (Clock beginModule complete Completed clean)

-- The host projection does not replace the module's reaction engine.
-- Only the assertion counters, catch frame and report list are observed.
def observation (n : Nat) (ok : Bool) : ModuleAsync.World :=
  { engine := {}, assertions := n, failures := if ok then 0 else 1 }

def deliver (name : String) (n : Nat) (ok : Bool) (err : Async.Value) : ModuleAsync.Answer :=
  let out := if ok then ModuleAsync.normal else Async.Outcome.rejected err
  let body := some (out,observation n ok)
  ModuleAsync.proceed (ModuleAsync.recover body name (ModuleAsync.run (.done (some []))))
    (fun _ => ModuleAsync.run (.done none))

def Reported (n : Nat) (ok : Bool) : Prop :=
  ∀ name err, ∃ s, deliver name n ok err = some (ModuleAsync.normal,s) ∧
    s.assertions = n ∧ s.failures = (if ok then 0 else 1) ∧
    s.reports.reverse = (if ok then [false] else [true,false])

theorem reported (n : Nat) (ok : Bool) : Reported n ok := by
  intro name err
  cases ok with
  | true => exact ⟨ModuleAsync.report (observation n true) false,rfl,rfl,rfl,rfl⟩
  | false =>
    let s := observation n false
    let t := ModuleAsync.report s true
    have caught : ModuleAsync.recover (some (.rejected err,s)) name
        (ModuleAsync.run (.done (some []))) = some (ModuleAsync.normal,t) :=
      ModuleAsync.caught (by rfl)
    refine ⟨ModuleAsync.report t false,?_,rfl,rfl,rfl⟩
    change ModuleAsync.proceed (ModuleAsync.recover (some (.rejected err,s)) name
      (ModuleAsync.run (.done (some [])))) (fun _ => ModuleAsync.run (.done none)) = _
    rw [caught]
    rfl

structure Execution (p : Program) (verdict : Bool) : Prop where
  ran : ∃ initial c after last final,
    start p.code.global p.code.subject = some initial ∧
    beginModule = some c ∧ Suspensions c p.values after ∧
    Driver p.code.subject p.code.statements c (.naming initial p.code.items) after final verdict ∧
    complete after result = some (result,last) ∧ Completed after result last ∧ clean last ∧
    last.history = p.values.map event ++ [(.moduleDone,result)] ∧
    last.history.length = p.code.items.length + p.code.statements.length + 1
  reports : Reported p.code.statements.length verdict
  successful : verdict = true → p.code.success

def Program.run (p : Program) : Option Bool := do
  let first ← p.code.prepare
  judge first p.code.statements

theorem executed {ts p b} (input : Parsed ts p) (ok : Program.run p = some b) :
    Execution p b := by
  obtain ⟨first,setup,tests⟩ := Assign.bind_some_iff.mp ok
  have prepared := prepared_iff.mp setup
  refine ⟨?_,reported _ _,?_⟩
  · obtain ⟨initial,ready,_,beginning,collected,_,global,finish⟩ := prepared
    obtain ⟨names,items,more⟩ := Assign.bind_some_iff.mp input.order
    obtain ⟨refs,checks,values⟩ := Assign.bind_some_iff.mp more
    obtain ⟨c,after,last,boot,jobs,ok,done,idle,history⟩ := schedule p.values
    have eq : names ++ refs = p.values := Option.some.inj values
    obtain ⟨final,driver⟩ := duringBuild collected finish global tests items checks
      (show Suspensions c (names ++ refs) after from eq.symm ▸ jobs)
    refine ⟨initial,c,after,last,final,beginning,boot,jobs,driver,ok,done,idle,history,?_⟩
    rw [history,List.length_append,List.length_map,input.count]
    rfl
  · intro yes
    subst b
    obtain ⟨final,done⟩ := passed tests
    exact ⟨first,final,prepared,done⟩

def table (name : String) : Modules.Table := [(name,.valid {})]

def readOne (file : Modules.File) (header body : String) : Option Program := do
  guard (decide (Modules.fileFormat file.name = some .javascript))
  guard (decide (file.source = header ++ body))
  guard (headerOK header)
  guard (decide (Modules.link (table file.name) file.name = some .ready))
  let .ok ts := lexAll body | none
  parse ts

def probeParts (files : List Modules.File) (header body : String) : Option Bool := do
  let [file] := files | none
  let p ← readOne file header body
  p.run

def probe : List Modules.File → Option Bool
  | [f] => probeParts [f] "" f.source
  | _ => none

def check (files : List Modules.File) (header body : String) : Bool :=
  (probeParts files header body).getD false

def Outcome (files : List Modules.File) (b : Bool) : Prop :=
  ∃ f header body ts p, files = [f] ∧ Modules.fileFormat f.name = some .javascript ∧
    f.source = header ++ body ∧ headerOK header = true ∧ lexAll body = .ok ts ∧
    parse ts = some p ∧ Parsed ts p ∧ Modules.Links (table f.name) f.name .ready ∧ Execution p b

abbrev Pass (files : List Modules.File) := Outcome files true

theorem reached {files header body b} (ok : probeParts files header body = some b) :
    Outcome files b := by
  unfold probeParts at ok
  split at ok
  next file =>
    obtain ⟨p,input,run⟩ := Assign.bind_some_iff.mp ok
    unfold readOne at input
    obtain ⟨_,format,input⟩ := Assign.bind_some_iff.mp input
    obtain ⟨_,bind,input⟩ := Assign.bind_some_iff.mp input
    obtain ⟨_,comment,input⟩ := Assign.bind_some_iff.mp input
    obtain ⟨_,link,input⟩ := Assign.bind_some_iff.mp input
    split at input
    next ts lex =>
      have accepted := parsed input
      exact ⟨file,header,body,ts,p,rfl,of_decide_eq_true (required format),
        of_decide_eq_true (required bind),required comment,lex,input,accepted,
        Modules.link_sound (of_decide_eq_true (required link)),executed accepted run⟩
    next => contradiction
  next => contradiction

theorem sound {files header body} (ok : check files header body = true) : Pass files := by
  unfold check at ok
  cases h : probeParts files header body with
  | none => rw [h] at ok; contradiction
  | some b =>
    rw [h] at ok
    change b = true at ok
    exact reached (ok ▸ h)

end JsProof.Test262.ModuleAwaitKeys
