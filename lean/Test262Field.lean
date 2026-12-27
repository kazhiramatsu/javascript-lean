import Test262FieldParse
import Test262FieldDefine
import Test262FieldObserve

/-!
Ordered evidence for every assertion including all effects of the pinned
property helper. The certificate is tied to the Test262 Script variant.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fields
open Values Objects

def execute (env : Env) (h : Store) : List Check → Option (List Event × Store)
  | [] => some ([],h)
  | c :: rest => do
    let (event,next) ← step env h c
    let (tail,after) ← execute env next rest
    return (event :: tail,after)

inductive Completes (env : Env) : Store → List Check → List Event → Store → Prop
  | done : Completes env h [] [] h
  | next : Passed env h c event after → Completes env after rest tail final →
      Completes env h (c :: rest) (event :: tail) final

theorem completed {env h cs events final} (ok : execute env h cs = some (events,final)) :
    Completes env h cs events final := by
  induction cs generalizing h events with
  | nil => cases ok; exact .done
  | cons c rest ih =>
    rw [execute] at ok
    obtain ⟨⟨evt,next⟩,first,ok⟩ := splitBind ok
    obtain ⟨⟨tail,after⟩,more,ok⟩ := splitBind ok
    cases ok
    exact .next (passed first) (ih more)

theorem Completes.count {env h cs events final} (run : Completes env h cs events final) :
    events.length = cs.length := by
  induction run with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

theorem Completes.at_check {env h pre c post events final}
    (run : Completes env h (pre ++ c :: post) events final) :
    ∃ before first event after last,
      Completes env h pre first before ∧ Passed env before c event after ∧
      Completes env after post last final ∧ events = first ++ event :: last := by
  induction pre generalizing h events with
  | nil =>
    cases run with
    | next check rest => exact ⟨_,[],_,_,_,.done,check,rest,rfl⟩
  | cons a pre ih =>
    rw [List.cons_append] at run
    cases run with
    | next start rest =>
      obtain ⟨before,first,event,after,last,left,check,right,order⟩ := ih rest
      cases order
      exact ⟨_,_ :: first,_,_,_,.next start left,check,right,rfl⟩

theorem Completes.at_probe {env h pre p post events final}
    (run : Completes env h (pre ++ .property p :: post) events final) :
    ∃ before first old after last,
      Completes env h pre first before ∧ p.Verified env before old after ∧
      p.site.present env after = some false ∧ p.run env after = none ∧
      Completes env after post last final ∧ events = first ++ .property old p.enumerable :: last := by
  obtain ⟨before,first,event,after,last,left,check,right,order⟩ := run.at_check
  cases check with
  | property verified =>
    exact ⟨_,_,_,_,_,left,verified,verified.absent.1,verified.absent.2,right,order⟩

def Program.run (p : Program) : Option (List Event × Store) := do
  let (env,h) ← p.subject.start
  execute env h p.checks

def Program.check (p : Program) : Bool := p.run.isSome

def Program.success (p : Program) : Prop :=
  ∃ env h events after, p.subject.Ready env h ∧ Completes env h p.checks events after

theorem Program.sound {p : Program} (ok : p.check = true) : p.success := by
  obtain ⟨⟨events,after⟩,done⟩ := (is_some p.run).mp ok
  rw [run] at done
  obtain ⟨⟨env,h⟩,start,done⟩ := splitBind done
  exact ⟨env,h,events,after,Subject.ready start,completed done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.checks.any Check.descriptor = true ∧ p.success

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,parsed_probe parsed,Program.sound ok⟩
end JsProof.Test262.Classes.Fields
