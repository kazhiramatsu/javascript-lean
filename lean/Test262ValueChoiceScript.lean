import Test262ValueChoiceCommand
import Test262CompletionsValue

/-!
The whole script must finish in a successful assertion. The resulting list of events has exactly the source order, kind and message of each assertion, even when assignments reset x between probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ValueChoice
open Values (Tree Logical Output Interpreter)
open GeneratorMeta (V flag)
open Objects (Heap Outcome)
open Objects.Compound (chain)
open Objects.Properties (truthy)
open Values (Datum Text Number)
open GeneratorMeta (num ascii key str unpack repack)
open Objects (Object ObjectId Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

def record : Option Probe → List Probe → List Probe
  | none,rest => rest
  | some x,rest => x::rest

def run (h : World) : List Command → Option (World × List Probe)
  | [] => some (h,[])
  | c::cs => do
    let (u,e) ← step h c
    let (t,events) ← run u cs
    pure (t,record e events)

inductive Acts : World → List Command → World → List Probe → Prop where
  | nil : Acts h [] h []
  | cons (one : Done h c u event) (tail : Acts u cs t events) :
      Acts h (c::cs) t (record event events)

theorem run_iff {h cs t events} : run h cs = some (t,events) ↔ Acts h cs t events := by
  induction cs generalizing h t events with
  | nil =>
    constructor
    · intro s; cases s; exact .nil
    · intro s; cases s; rfl
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨⟨u,event⟩,head,ok⟩ := unpack ok
      obtain ⟨⟨_,tail⟩,rest,ok⟩ := unpack ok
      cases ok
      exact .cons (step_iff.mp head) (ih.mp rest)
    · intro s
      cases s with
      | cons one tail => exact repack (step_iff.mpr one) (repack (ih.mpr tail) rfl)

def requests : List Command → List (Bool × Option Text)
  | [] => []
  | .assign _ :: rest => requests rest
  | .same _ _ msg :: rest => (false,msg)::requests rest
  | .throws _ msg :: rest => (true,msg)::requests rest

def Probe.request : Probe → Bool × Option Text
  | .same _ _ msg => (false,msg)
  | .thrown _ msg => (true,msg)

theorem Acts.in_order {h cs t events} (ok : Acts h cs t events) :
    events.map Probe.request = requests cs := by
  induction ok with
  | nil => rfl
  | cons one _ tail =>
    cases one with
    | assign _ _ => exact tail
    | same _ _ | throws _ _ => exact congrArg (List.cons _) tail

def completed : List Command → Bool
  | [] => false
  | [.assign _] => false
  | [_] => true
  | _ :: rest => completed rest

theorem Acts.observes {h cs t events} (ok : Acts h cs t events)
    (last : completed cs = true) : events ≠ [] := by
  induction ok with
  | nil => cases last
  | @cons _ c _ event cs _ es one rest ih =>
    intro missing
    cases one with
    | assign _ _ =>
      cases cs with
      | nil => cases last
      | cons _ _ => exact ih last missing
    | same _ _ | throws _ _ => cases missing

def execute (p : Program) : Option (World × List Probe) := do
  guard (completed p.body)
  let h ← prepare p
  run h p.body

structure Executed (p : Program) (t : World) (events : List Probe) : Prop where
  last : completed p.body = true
  sequence : ∃ h, Prepared p h ∧ Acts h p.body t events

theorem execute_iff {p t events} : execute p = some (t,events) ↔ Executed p t events := by
  constructor
  · intro ok
    obtain ⟨_,stop,ok⟩ := unpack ok
    obtain ⟨h,prepared,body⟩ := unpack ok
    exact ⟨allowed stop,h,prepare_iff.mp prepared,run_iff.mp body⟩
  · rintro ⟨last,h,setup,body⟩
    exact repack (permit last) (repack (prepare_iff.mpr setup) (run_iff.mpr body))

theorem Executed.calls {p t events} (ok : Executed p t events) :
    events ≠ [] ∧ events.map Probe.request = requests p.body := by
  obtain ⟨_,_,ran⟩ := ok.sequence
  exact ⟨ran.observes ok.last,ran.in_order⟩

def check (p : Program) : Bool :=
  match execute p with
  | some _ => true
  | none => false

def scriptResult (strict : Bool) :=
  let directive := if strict then Completions.returned (.text (ascii "use strict"))
    else Completions.empty
  (Completions.append directive (Completions.returned .undef)).asValue

structure Effects (strict : Bool) (p : Program) : Prop where
  success : ∃ t events, Executed p t events
  last : scriptResult strict = .undef

theorem check_iff (strict : Bool) (p : Program) : check p = true ↔ Effects strict p := by
  constructor
  · intro ok
    unfold check at ok
    cases ran : execute p with
    | none => rw [ran] at ok; cases ok
    | some out =>
      obtain ⟨t,events⟩ := out
      exact ⟨⟨t,events,execute_iff.mp ran⟩,by cases strict <;> rfl⟩
  · intro ok
    obtain ⟨t,events,done⟩ := ok.success
    rw [check,execute_iff.mpr done]

end JsProof.Test262.ValueChoice
