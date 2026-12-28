import Test262TryErrorsAllocate

/-!
Throw the fresh object, convert that same object in the handler and retain every heap update. Every admitted finally clause writes and then checks fin. A normal finalizer does not replace the handler's undefined result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryErrors
open JsProof.Values (Text)
open ErrorFamily (World)
open GeneratorMeta (V unpack repack)

inductive Mark where
  | none | third | sixth
  deriving Lean.ToExpr

structure State where
  world : World := {helpers := .plain}
  third : Option Nat := none
  sixth : Option Nat := none
  fin : Option Nat := none

structure Last where
  assigned : Nat
  want : Nat
  deriving Lean.ToExpr

structure Trial where
  mark : Mark
  call : Invocation
  expected : Text
  cleanup : Option Last
  deriving Lean.ToExpr

def Trial.start (p : Trial) (s : State) :=
  let s := if p.cleanup.isSome then {s with fin := some 0} else s
  match p.mark with
  | .none => s
  | .third => {s with third := some 0}
  | .sixth => {s with sixth := some 0}

def Trial.attempt (p : Trial) : TryFlow.Action State V := fun s => do
  let (v,w) ← p.call.create s.world
  pure (.thrown v,{s with world := w})

def Trial.handler (p : Trial) : TryFlow.Handler State V := fun v s => do
  let (t,w) ← toString s.world v
  guard (decide (t = p.expected))
  pure (.normal (some .undef),{s with world := w})

def Trial.finish (p : Trial) : Option (TryFlow.Action State V) := do
  let last ← p.cleanup
  pure (fun s => some (.normal (some (.primitive (.number (.ofNat last.assigned)))),
    {s with fin := some last.assigned}))

def Trial.observe (p : Trial) (s : State) :=
  match p.cleanup with
  | none => true
  | some last => decide (s.fin = some last.want)

def trial (p : Trial) (s : State) : Option State := do
  let (.normal _,t) ← TryFlow.run .undef p.attempt (some p.handler) p.finish (p.start s) | none
  guard (p.observe t)
  pure t

def Passed (p : Trial) (s t : State) :=
  ∃ slot, TryFlow.Execution .undef p.attempt (some p.handler) p.finish
    (p.start s) (.normal slot,t) ∧ p.observe t = true

theorem trial_iff {p s t} : trial p s = some t ↔ Passed p s t := by
  constructor
  · intro hit
    obtain ⟨⟨r,u⟩,ran,hit⟩ := unpack hit
    cases r with
    | normal slot =>
      obtain ⟨_,ok,out⟩ := unpack hit
      cases out
      exact ⟨slot,TryFlow.run_iff.mp ran,GeneratorMeta.guarded ok⟩
    | _ => cases hit
  · rintro ⟨slot,ran,ok⟩
    refine repack (TryFlow.run_iff.mpr ran) ?_
    change (guard (p.observe t = true) >>= _) = _
    rw [ok];rfl

def Trial.commit (p : Trial) (s : State) :=
  match p.cleanup with
  | none => s
  | some last => {s with fin := some last.assigned}

theorem cleanup_iff {p : Trial} {s t : State} {slot} :
    TryFlow.Cleaned .undef p.finish (.normal (some .undef),s) (.normal slot,t) ↔
      slot = some .undef ∧ t = p.commit s := by
  rw [← TryFlow.cleaned_iff]
  unfold Trial.finish Trial.commit
  cases p.cleanup with
  | none =>
    constructor
    · intro eq;cases eq;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | some finish =>
    constructor
    · intro eq;cases eq;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl

def Consumed (p : Trial) (s t : State) :=
  ∃ v h w, p.call.create (p.start s).world = some (v,h) ∧
    toString h v = some (p.expected,w) ∧
    t = p.commit {p.start s with world := w} ∧ p.observe t = true

theorem consumed_iff {p s t} : Passed p s t ↔ Consumed p s t := by
  constructor
  · rintro ⟨slot,⟨_,_,tried,handler,done⟩,ok⟩
    obtain ⟨⟨v,h⟩,made,tried⟩ := unpack tried
    cases tried
    cases handler with
    | bypass no => cases no
    | caught eq body =>
      cases eq
      obtain ⟨⟨msg,w⟩,rendered,body⟩ := unpack body
      obtain ⟨_,same,body⟩ := unpack body
      cases body
      cases of_decide_eq_true (GeneratorMeta.guarded same)
      exact ⟨v,h,w,made,rendered,(cleanup_iff.mp done).2,ok⟩
  · rintro ⟨v,h,w,create,formatted,rfl,observed⟩
    have built : p.attempt (p.start s) = some (.thrown v,{p.start s with world := h}) :=
      repack create rfl
    have caught : p.handler v {p.start s with world := h} =
        some (.normal (some .undef),{p.start s with world := w}) := by
      refine repack formatted ?_
      change (guard (decide (p.expected = p.expected) = true) >>= _) = _
      rw [decide_eq_true rfl];rfl
    exact ⟨_,⟨_,_,built,.caught rfl caught,cleanup_iff.mpr ⟨rfl,rfl⟩⟩,observed⟩

theorem Passed.last {p s t last} (ok : Passed p s t)
    (cleanup : p.cleanup = some last) :
    t.fin = some last.assigned ∧ last.assigned = last.want := by
  obtain ⟨_,_,_,_,_,eq,yes⟩ := consumed_iff.mp ok
  have stored : t.fin = some last.assigned := by rw [eq,Trial.commit,cleanup]
  rw [Trial.observe,cleanup,stored] at yes
  exact ⟨stored,Option.some.inj (of_decide_eq_true yes)⟩

end JsProof.Test262.TryErrors
