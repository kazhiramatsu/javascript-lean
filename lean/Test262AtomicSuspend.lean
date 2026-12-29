import Test262AtomicSuspendWorker

/-!
The ES2023 diagnostic is indexed by execution site and strictness. Each accepted direction includes a non-empty status list and a witness of the first return at which the unmodified 2025 synchronous tail would differ.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSuspend
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Notice Steps initial Finished)
open AtomicImmediate (Delay clamp Receiver)

def succeeds (worker strict : Bool) (p : Program) := (run worker strict p).isSome

def check (worker : Bool) (p : Program) := succeeds worker false p && succeeds worker true p

def Effects (worker : Bool) (p : Program) := ∀ strict, ∃ xs, Runs worker strict p xs

theorem succeeds_iff :
    succeeds worker strict p = true ↔ ∃ xs, Runs worker strict p xs := by
  constructor
  · intro ok
    cases result : run worker strict p with
    | none => rw [succeeds,result] at ok; cases ok
    | some xs => exact ⟨xs,run_iff.mp result⟩
  · rintro ⟨xs,ok⟩
    rw [succeeds,run_iff.mpr ok]; rfl

theorem check_iff (worker : Bool) (p : Program) :
    check worker p = true ↔ Effects worker p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def Difference (p : Program) :=
  ∃ rest, p.claims = timed::rest ∧
    ∀ a, syncTail2025 (admit a []) = (notified,[.blocking a]) ∧
      Harness.same (.text timed) (.text (syncTail2025 (admit a [])).1) ≠ true

theorem different (ran : Runs worker strict p ys) : Difference p := by
  obtain ⟨_,_,_,more,_,_,_,claims,_,_,neq⟩ := ran.boundary
  exact ⟨messages more,claims,fun _ => ⟨rfl,neq⟩⟩

def Diagnostic2023 (worker strict : Bool) (src : String) :=
  ∃ ts p ys, LexedWith lex strict src ts ∧ parse worker ts = some p ∧
    Runs worker strict p ys ∧ Difference p

theorem pass_both (worker : Bool) {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse worker ts = some p)
    (ok : check worker p = true) (strict : Bool) :
    Diagnostic2023 worker strict (script strict raw) := by
  obtain ⟨ys,ran⟩ := (check_iff worker p).mp ok strict
  exact ⟨ts,p,ys,lexedWith lex bind comment tokens strict,parsed,ran,different ran⟩

theorem Diagnostic2023.replay (ok : Diagnostic2023 worker strict src) :
    ∃ ts p ys, LexedWith lex strict src ts ∧ parse worker ts = some p ∧
      run worker strict p = some ys ∧ Difference p := by
  obtain ⟨ts,p,ys,lexed,read,ran,delta⟩ := ok
  exact ⟨ts,p,ys,lexed,read,run_iff.mpr ran,delta⟩

theorem Diagnostic2023.direct (ok : Diagnostic2023 false strict src) :
    ∃ ts p ys, LexedWith lex strict src ts ∧ readDirect ts = some (p,[]) ∧
      Runs false strict p ys ∧ Difference p ∧
      ∀ little, Serial p.view.format (p.view.data little) (reads p.view ys) zeros zeros := by
  obtain ⟨ts,p,ys,lexed,read,ran,delta⟩ := ok
  exact ⟨ts,p,ys,lexed,consumed read,ran,delta,ran.readsZero⟩

theorem Diagnostic2023.worker (ok : Diagnostic2023 true strict src) (little : Bool) :
    ∃ ts p ys text, LexedWith lex strict src ts ∧ Spawned ts p text ∧
      Runs true strict p ys ∧ Difference p ∧
      ∀ events last, Steps (initial (messages ys)) events last →
        ∃ rest t, Steps last rest t ∧ Finished t ∧ t.received = p.claims ∧
          Joint p.view little (afterMark p.view ys (events ++ rest)) := by
  obtain ⟨ts,p,ys,lexed,read,ran,delta⟩ := ok
  obtain ⟨text,child⟩ := generated read
  refine ⟨ts,p,ys,text,lexed,child,ran,delta,?_⟩
  intro events last prefixRun
  obtain ⟨rest,t,steps,done,all,joined⟩ := progress p.view ys little prefixRun
  exact ⟨rest,t,steps,done,all.trans ran.same,joined⟩

end JsProof.Test262.AtomicSuspend
