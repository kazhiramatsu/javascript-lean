import FlowLexicalInitLookup
import Test262ForOfScopeFresh

/-!
A resolved slot is either outside the loop, uninitialized at the head,
or an index into the append-only history. A dangling address blocks the
read. A missing name and a temporal error both raise ReferenceError on
a value read, but typeof distinguishes them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalMemory
open Flow.Linear
open AnnexEvalComposition (Trace)
open LexicalInitComposition (resolve resolve_eq)
open ForOf.Lexical (Address Closure Local Memory Environment Answer Slot Atom)
variable {h t : Memory} {f : Closure} {env : Environment} {answer : Answer} {v : Atom}


def loadAt (addr : Option Address) : Code Memory Answer :=
  match addr with
  | none => .done .referenceError
  | some i => .read fun h => fetch (h.lookup i) fun slot =>
      match slot with
      | .tdz => .done .referenceError
      | .initialized x => .done (.normal x)

def load (env : Environment) : Code Memory Answer := (resolve env).bind loadAt

theorem load_eq (env : Environment) (h : Memory) :
    effect (load env) h = (ForOf.Lexical.load h env).map (fun result => (result,h)) := by
  rw [load,sequence,resolve_eq,ForOf.Lexical.load]
  cases AsyncNamedScope.get env with
  | none => rfl
  | some addr =>
    dsimp only [Bind.bind,Option.bind,loadAt]
    rw [effect,Flow.Linear.lookup]
    cases h.lookup addr with
    | none => rfl
    | some slot => cases slot <;> rfl

theorem load_iff : Trace (load env) h answer t ↔
    ForOf.Lexical.load h env = some answer ∧ h = t := by
  rw [Trace,trace_iff,load_eq]
  cases ForOf.Lexical.load h env with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some => rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq]

def probeType (env : Environment) : Code Memory Answer :=
  (resolve env).bind fun addr =>
    if addr.isNone then .done (.normal .undef)
    else (loadAt addr).bind fun result =>
      match result with
      | .normal _ => .done (.normal .undef)
      | .referenceError => .done .referenceError

theorem probe_eq (env : Environment) (h : Memory) :
    effect (probeType env) h = (ForOf.Lexical.typeStatement h env).map (fun result => (result,h)) := by
  rw [probeType,sequence,resolve_eq,ForOf.Lexical.typeStatement]
  have prior := load_eq env h
  rw [load,sequence,resolve_eq] at prior
  dsimp only [Bind.bind,Option.bind] at prior ⊢
  cases eq : AsyncNamedScope.get env with
  | none => rfl
  | some i =>
    rw [eq] at prior
    rw [ite_eq_right (show (some i).isNone ≠ true from Bool.false_ne_true),sequence,prior]
    cases ForOf.Lexical.load h env with
    | none => rfl
    | some r => cases r <;> rfl

def invoke (f : Closure) : Code Memory Answer :=
  match f.body with
  | .returning => load (none :: f.env)
  | .probeType => probeType (none :: f.env)

theorem invoke_eq (f : Closure) (h : Memory) :
    effect (invoke f) h = (f.invoke h).map (fun result => (result,h)) := by
  unfold invoke Closure.invoke
  cases f.body
  · exact load_eq _ _
  · exact probe_eq _ _

theorem invoke_iff : Trace (invoke f) h answer t ↔ f.invoke h = some answer ∧ h = t := by
  rw [Trace,trace_iff,invoke_eq]
  cases f.invoke h with
  | none => exact ⟨(fun h => nomatch h),fun h => nomatch h.1⟩
  | some => rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq]

theorem retain (seen : Trace (invoke f) h (.normal v) h) (fixed : Bool) (x : Atom) :
    Trace (invoke f) (h.bind fixed x) (.normal v) (h.bind fixed x) :=
  invoke_iff.mpr ⟨ForOf.Lexical.preserved (invoke_iff.mp seen).1 fixed x,rfl⟩

end JsProof.Test262.LexicalMemory
