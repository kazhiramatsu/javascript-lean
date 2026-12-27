import Test262ClassFactoryCall
import Test262ClassFactoryParse

/-!
Source-bound execution for two evaluations of a closed class factory.
The realm profile requires an isolated host with distinct intrinsic sets.
Its proof also distinguishes a TypeError thrown by the callee from an
exception whose constructor merely has the same name.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

def execute (w : World) : List Command → Option (List Event × World)
  | [] => some ([],w)
  | c :: rest => do
    let (event,next) ← step w c
    let (tail,final) ← execute next rest
    return (event :: tail,final)

inductive Completes : World → List Command → List Event → World → Prop where
  | done : Completes w [] [] w
  | next : Passed w c event after → Completes after rest tail final →
      Completes w (c :: rest) (event :: tail) final

theorem completed {w cs events final} (ok : execute w cs = some (events,final)) :
    Completes w cs events final := by
  induction cs generalizing w events with
  | nil => cases ok; exact .done
  | cons c rest ih =>
    rw [execute] at ok
    obtain ⟨⟨evt,next⟩,first,ok⟩ := splitBind ok
    obtain ⟨⟨tail,after⟩,more,ok⟩ := splitBind ok
    cases ok
    exact .next (passed first) (ih more)

theorem Completes.at_cmd {w pre c post events final}
    (run : Completes w (pre ++ c :: post) events final) :
    ∃ before first evt after last, Completes w pre first before ∧
      Passed before c evt after ∧ Completes after post last final ∧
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


theorem Passed.domains {w c evt next} (ok : Passed w c evt next) :
    next.origins = w.origins ∧ next.handles = w.handles := by
  cases ok with
  | action | compare => exact ⟨rfl,rfl⟩
  | throws fail =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := fail
    exact ⟨rfl,rfl⟩

theorem Completes.domains {w cmds events final} (ok : Completes w cmds events final) :
    final.origins = w.origins ∧ final.handles = w.handles := by
  induction ok with
  | done => exact ⟨rfl,rfl⟩
  | next step _ ih =>
    exact ⟨ih.1.trans step.domains.1,ih.2.trans step.domains.2⟩

theorem Completes.at_throws {w pre e q post events final}
    (run : Completes w (pre ++ .throws e q :: post) events final) :
    ∃ before first domain after last, Completes w pre first before ∧
      Denied before e q domain after ∧ Completes after post last final ∧
      events = first ++ .caught domain :: last ∧ before.origins = w.origins := by
  obtain ⟨_,_,_,_,_,left,step,right,order⟩ := run.at_cmd
  cases step with
  | throws ran => exact ⟨_,_,_,_,_,left,ran,right,order,left.domains.1⟩

def Program.run (p : Program) : Option (List Event × World) := do
  let w ← p.prepare
  execute w p.commands

def Program.check (p : Program) (realms : Bool) : Bool :=
  p.realms == realms && p.run.isSome

def Program.success (p : Program) : Prop :=
  ∃ w events final, p.Ready w ∧ Completes w p.commands events final

theorem Program.sound {p : Program} {realms} (ok : p.check realms = true) :
    p.realms = realms ∧ p.success := by
  rw [check,Bool.and_eq_true,beq_iff_eq] at ok
  cases ran : p.run with
  | none => rw [ran] at ok; cases ok.2
  | some out =>
    rcases out with ⟨events,final⟩
    rw [run] at ran
    obtain ⟨w,start,done⟩ := splitBind ran
    exact ⟨ok.1,w,events,final,prepared start,completed done⟩

def Pass (realms strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.valid = true ∧ p.realms = realms ∧ p.success

theorem pass (realms : Bool) {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check realms = true) (strict : Bool) : Pass realms strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,(parsed read).2,Program.sound ok⟩
end JsProof.Test262.Classes.Factory
