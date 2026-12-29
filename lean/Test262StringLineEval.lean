import Test262StringLineEvalState

/-!
A checked source either returns a one-unit string primitive or makes the original harness observe a ReferenceError constructed in the same realm. Both direct-eval paths require the original intrinsic and host string permission.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringLineEval
open Values (Text)
open GeneratorMeta (V ascii str key unpack repack)
open AnnexProperty (allowed permit)
open LiteralSpace (isLine)
open BranchSyntaxEval (space skip skip_gap)
open Objects.Compound
open ReferenceMissing (Heap Reply ctx initial callback raise make)
open WithEval (globalScope)

open ComputedReserved.Read (take)
open RelationOrder.Read (string)

inductive Program where
  | returns (arg expected : Text)
  | throws (arg : Text)
  deriving Lean.ToExpr

abbrev Tokens := RelationOrder.Tokens

def lex := RelationOrder.lex

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "assert",.dot] ts
  match ts with
  | .standard ⟨.word "sameValue",_⟩::t =>
    let (arg,t) ← string (← take [.lp,.word "eval",.lp] t)
    let (rhs,t) ← string (← take [.rp,.comma] t)
    let [] ← take [.rp,.semi] t | none
    pure (.returns arg rhs)
  | .standard ⟨.word "throws",_⟩::t =>
    let t ← take [.lp,.word "ReferenceError",.comma,.word "function",.lp,.rp,.lc,
      .word "eval",.lp] t
    let (arg,t) ← string t
    let [] ← take [.rp,.semi,.rc,.rp,.semi] t | none
    pure (.throws arg)
  | _ => none

def run (strict : Bool) : Program → Option Heap
  | .returns arg rhs => do
    let .unit u ← decode arg | none
    let (.normal v,t) ← invoke strict (.unit u) arg | none
    guard (v = .primitive (.text rhs))
    pure t
  | .throws arg => do
    let .separated ← decode arg | none
    observed strict arg

def Runs (strict : Bool) (p : Program) (last : Heap) :=
  match p with
  | .returns arg expected => ∃ u, Parsed arg (.unit u) ∧ expected = [u] ∧
      invoke strict (.unit u) arg = some (EvalResult.Completion.normal (.primitive (.text expected)),last) ∧
      last = initial
  | .throws arg => Parsed arg .separated ∧
      invoke strict .separated arg = some (raise .reference initial) ∧
      observed strict arg = some last ∧ last = (make .reference initial).2

theorem run_iff : run strict p = some h ↔ Runs strict p h := by
  cases p with
  | returns arg expected =>
    constructor
    · intro ok
      obtain ⟨kind,seen,ok⟩ := unpack ok
      cases kind with
      | separated => cases ok
      | unit u =>
        have parsed := decode_iff.mp seen
        obtain ⟨reply,ran,ok⟩ := unpack ok
        cases Option.some.inj (ran.symm.trans (invoked strict parsed))
        obtain ⟨_,same,ok⟩ := unpack ok
        cases ok
        cases allowed same
        exact ⟨u,parsed,rfl,invoked strict parsed,rfl⟩
    · rintro ⟨u,parsed,rfl,ran,rfl⟩
      exact repack (decode_iff.mpr parsed) (repack ran (repack (permit rfl) rfl))
  | throws arg =>
    constructor
    · intro ok
      obtain ⟨kind,seen,ok⟩ := unpack ok
      cases kind with
      | unit => cases ok
      | separated =>
        have parsed := decode_iff.mp seen
        exact ⟨parsed,invoked strict parsed,ok,
          Option.some.inj (Eq.trans (Eq.symm ok) (caught strict parsed))⟩
    · rintro ⟨parsed,_,ran,_⟩
      exact repack (decode_iff.mpr parsed) ran

def succeeds (strict : Bool) (p : Program) := (run strict p).isSome

def check (p : Program) := succeeds false p && succeeds true p

def Effects (p : Program) := ∀ strict, ∃ last, Runs strict p last

theorem succeeds_iff {p mode} : succeeds mode p = true ↔ ∃ last, Runs mode p last := by
  constructor
  · intro ok
    cases result : run mode p with
    | none => rw [succeeds,result] at ok; cases ok
    | some last => exact ⟨last,run_iff.mp result⟩
  · rintro ⟨last,ok⟩
    rw [succeeds,run_iff.mpr ok]; rfl

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨last,run⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,steps⟩⟩

end JsProof.Test262.StringLineEval
