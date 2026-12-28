import Test262WithCaptureFrames

/-!
An ordered series of observations runs in the final heap. The primitive comparisons are exact structural equalities on canonical literals, including text, flags, null and undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithCapture
open Objects
open WithEval (environment globalScope)
open GeneratorMeta (key flag unpack repack)

inductive Plan where
  | deletion (old : V)
  | before (next : V)
  | after (old next : V)
  | argument (placement : Placement) (v : V)
  | shadow (old next : V)
  | primitive (input old next : V)
  | invalid (input next : V)
  | abrupt (before old next payload skipped : V)
  | close (old next outer : V)
  | openAt (outer field evaluated next : V)
  deriving Repr, Lean.ToExpr

inductive Mode where
  | script | eval
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  plan : Plan
  expected : List V
  deriving Repr, Lean.ToExpr

def family (p : Program) : Mode :=
  match p.plan with
  | .openAt .. => .eval
  | _ => .script

def property (id : Nat) (x : String) (h : Store) : Option (V × Store) := do
  let (.normal v,t) ← Objects.get (ctx x).calls h id (key x) (.object id) h.nodes.length | none
  pure (v,t)

def run : Plan → Option (List V × Store)
  | .deletion old => do
    let s ← normal reassign (objectState old)
    let (a,t) ← property 1 "test262id" s.heap
    let (b,u) ← load "test262id" globalScope ⟨s.chain,t⟩
    pure ([a,b],u)
  | .before next => do
    let (v,h) ← call "f" (← before next)
    pure ([v],h)
  | .after old next => do
    let (v,h) ← call "f" (← inside old next)
    pure ([v],h)
  | .argument loc v => do
    let (w,h) ← nested loc v
    pure ([w],h)
  | .shadow old next => do
    let s ← outside next (assigned old)
    pure ([flag true],s.heap)
  | .primitive input old next => do
    let s ← boxed input old next
    let (w,h) ← load "foo" globalScope s
    pure ([w],h)
  | .invalid input next => do
    let block := write "x" globalScope (constant next)
    let s ← normal (mustThrow badObject (under input block) (TryFlow.raise (.object 12))) absent
    pure ([],s.heap)
  | .abrupt before old next payload skipped => do
    let s ← normal (caught next payload skipped) (changes before old)
    let (a,t) ← load "a" globalScope s
    let (b,u) ← property 1 "a" t
    pure ([a,b],u)
  | .close old next outer => do
    let s ← closes old next outer
    let (a,t) ← call "probeBody" s
    let (b,u) ← load "x" globalScope ⟨s.chain,t⟩
    pure ([a,b],u)
  | .openAt outer field evaluated next => do
    let s ← opens outer field evaluated next
    let (a,t) ← call "probeBefore" s
    let (b,u) ← call "probeExpr" ⟨s.chain,t⟩
    let (c,w) ← call "probeBody" ⟨s.chain,u⟩
    pure ([a,b,c],w)

def check (p : Program) := decide ((run p.plan).map Prod.fst = some p.expected)

def Observed (p : Program) := ∃ t, run p.plan = some (p.expected,t)

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,decide_eq_true_eq]
  constructor
  · intro ok
    cases result : run p.plan with
    | none => rw [result] at ok;cases ok
    | some pair =>
      obtain ⟨v,t⟩ := pair
      rw [result] at ok
      exact ⟨t,result.trans (congrArg (fun a => some (a,t)) (Option.some.inj ok))⟩
  · rintro ⟨t,ok⟩
    rw [ok]; rfl

theorem close_observes (a b c) : Observed ⟨.close a b c,[b,c]⟩ := ⟨_,rfl⟩

theorem open_observes (a b c d) :
    Observed ⟨.openAt a b c d,[c,c,d]⟩ := ⟨_,rfl⟩

theorem abrupt_observes (a b c d e) :
    Observed ⟨.abrupt a b c d e,[a,c]⟩ := ⟨_,rfl⟩

theorem delete_observes (old) :
    Observed ⟨.deletion old,[flag true,.undef]⟩ := ⟨_,rfl⟩

end JsProof.Test262.WithCapture
