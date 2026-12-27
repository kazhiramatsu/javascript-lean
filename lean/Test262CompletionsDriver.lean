import Test262CompletionsOuter

/-!
A successful case requires the entire evaluated string to decode,
declaration instantiation and execution to return normally, the direct
eval result to match SameValue, and any script-level result variable to
receive that value. Eval bindings can flow into the next comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions
open Values (Text)
open GeneratorMeta (unpack repack)

structure Driver (α : Type) where
  read : Bool → Tokens → Option α
  lexical : α → Bool
  eval : α → Action

def World.publish (w : World) (sink : Sink) (v : Scalar) : World :=
  match sink with
  | .direct => w
  | .named x => {w with globals := (x,.data v) :: w.globals}

def Message.success : Message → Option Text
  | .absent => none
  | .constant m => some m
  | .rendered m => some (m ++ GeneratorMeta.ascii "undefined")

structure Observation where
  raw : Completion
  actual : Scalar
  message : Option Text
  events : List Event
  deriving DecidableEq

def Assertion.observe (a : Assertion) (c : Completion) (s : State) : Observation :=
  ⟨c,c.asValue,a.message.success,s.log⟩

variable {α : Type}

def one (d : Driver α) (strict : Bool) (w : World) (a : Assertion) :
    Option (Observation × World) := do
  let ts ← nested a.text
  let p ← d.read strict ts
  let prepared := w.publish a.sink .undef
  let (c,s) ← d.eval p (prepared.enter strict (d.lexical p))
  guard (c.kind = .normal)
  guard (Harness.same c.asValue.datum a.expected.datum)
  let outside := prepared.leave strict (d.lexical p) s
  return (a.observe c s,outside.publish a.sink c.asValue)

structure Step (d : Driver α) (strict : Bool) (w : World) (a : Assertion)
    (o : Observation) (t : World) : Prop where
  computation : ∃ ts p s,
    nested a.text = some ts ∧ d.read strict ts = some p ∧
    d.eval p ((w.publish a.sink .undef).enter strict (d.lexical p)) = some (o.raw,s) ∧
    o = a.observe o.raw s ∧
    t = ((w.publish a.sink .undef).leave strict (d.lexical p) s).publish a.sink o.actual
  normal : o.raw.kind = .normal
  value : o.actual = o.raw.asValue
  agrees : o.actual.datum = a.expected.datum

variable {d : Driver α} {strict : Bool} {w t : World} {a : Assertion} {o : Observation}

theorem step_iff : one d strict w a = some (o,t) ↔ Step d strict w a o t := by
  rw [one]
  constructor
  · intro h
    obtain ⟨ts,tokenized,h⟩ := unpack h
    obtain ⟨p,parsed,h⟩ := unpack h
    obtain ⟨⟨c,s⟩,run,h⟩ := unpack h
    obtain ⟨_,normal,h⟩ := unpack h
    obtain ⟨_,same,h⟩ := unpack h
    cases h
    exact ⟨⟨ts,p,s,tokenized,parsed,run,rfl,rfl⟩,ScopeEval.allowed normal,rfl,
      (Harness.same_iff _ _).mp (ScopeEval.allowed same)⟩
  · intro step
    obtain ⟨ts,p,s,tokenized,parsed,run,obs,after⟩ := step.computation
    refine repack tokenized (repack parsed (repack run ?_))
    have ok := (Harness.same_iff _ _).mpr (step.value ▸ step.agrees :
      o.raw.asValue.datum = a.expected.datum)
    dsimp only
    rw [step.normal,ok]
    change some (a.observe o.raw s,_) = _
    rw [← obs,after,step.value]

theorem Step.source (ok : Step d strict w a o t) :
    ∃ ts p s, (ScopeEval.Inner.code a.text).map Char.toNat = a.text ∧
      Scanned false (ScopeEval.Inner.code a.text) ts ∧ d.read strict ts = some p ∧
      d.eval p ((w.publish a.sink .undef).enter strict (d.lexical p)) = some (o.raw,s) ∧
      o.events = s.log := by
  obtain ⟨ts,p,s,tokenized,parsed,run,obs,_⟩ := ok.computation
  exact ⟨ts,p,s,(decoded tokenized).1,(decoded tokenized).2,parsed,run,
    congrArg Observation.events obs⟩

theorem Step.strict_frame (ok : Step d true w a o t) (inline : a.sink = .direct) :
    t.globals = w.globals := by
  obtain ⟨_,p,s,_,_,_,_,after⟩ := ok.computation
  rw [after,inline]
  exact (private_environment w s true (d.lexical p) (.inl rfl)).2

theorem Step.message (ok : Step d strict w a o t) : o.message = a.message.success := by
  obtain ⟨_,_,_,_,_,_,obs,_⟩ := ok.computation
  exact congrArg Observation.message obs

end JsProof.Test262.Completions
