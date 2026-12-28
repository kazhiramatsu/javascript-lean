import Test262ChainFlow
import Test262EvalScopesQuery

/-!
The intrinsic is obtained via actual environment resolution. Both a local const and an arrow parameter shadow the global lexical a. The same inner source and heap yield different bindings for direct and indirect eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainEval
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops run Runs run_iff)
open EvalScopes (State Store Memory evaluator setCell lookupValue load Loaded)

inductive Caller where
  | ordinary
  | arrow
  deriving Lean.ToExpr

def root (a : V) : State :=
  let s := EvalScopes.initial [EvalScopes.variableSlot "fn" EvalScopes.testcase] []
  let r := s.frame 0
  {r.bind 0 "a" a with outer := r.chain}

def Caller.enter (c : Caller) (strict : Bool) (outer inner : V) : State :=
  let s := root outer
  match c with
  | .ordinary => (s.call 1 strict).bind 1 "a" inner
  | .arrow => (s.frame 2).bind 2 "a" inner

theorem intrinsic (c : Caller) (strict : Bool) (outer inner : V) :
    load (c.enter strict outer inner) strict "eval" =
      some (evaluator,c.enter strict outer inner) := by
  cases c <;> cases strict <;> rfl

theorem before_global (a : V) (strict : Bool) :
    Loaded (root a) strict "fn" EvalScopes.testcase (root a) ∧
    Loaded (root a) strict "a" a (root a) :=
  ⟨EvalScopes.load_iff.mp (by cases strict <;> rfl),
   EvalScopes.load_iff.mp (by cases strict <;> rfl)⟩

theorem local_read (c : Caller) (strict : Bool) (outer inner : V) :
    let s := c.enter strict outer inner
    load (s.enter 3 true) strict "a" = some (inner,s.enter 3 true) := by
  cases c <;> cases strict <;> rfl

theorem global_read (c : Caller) (strict : Bool) (outer inner : V) :
    let s := c.enter strict outer inner
    load (s.enter 3 false) false "a" = some (outer,s.enter 3 false) := by
  cases c <;> rfl

def expression : Tokens → Bool
  | [⟨.word "a",_⟩] | [⟨.word "a",_⟩,⟨.semi,_⟩] => true
  | _ => false

def decode (text : Text) : Option (EvalResult.Decoded Unit) := do
  let ts ← AnnexConflict.rescan text
  guard (expression ts = true)
  pure (.body false ())

def CheckedSource (text : Text) :=
  ∃ ts, AnnexConflict.rescan text = some ts ∧ AnnexConflict.Recovered text ts ∧
    expression ts = true

theorem decoded {text result} (ok : decode text = some result) :
    result = .body false () ∧ CheckedSource text := by
  obtain ⟨ts,scan,ok⟩ := unpack ok
  obtain ⟨_,g,ok⟩ := unpack ok
  cases ok
  exact ⟨rfl,ts,scan,AnnexConflict.rescan_sound scan,allowed g⟩

theorem source_iff {text} : decode text = some (.body false ()) ↔ CheckedSource text := by
  constructor
  · intro ok; exact (decoded ok).2
  · rintro ⟨_,scan,_,read⟩
    exact repack scan (repack (permit read) rfl)

def engine : EvalResult.Engine Unit State where
  parse := decode
  eval direct strict _ s := do
    let (v,t) ← load (s.enter 3 direct) strict "a"
    pure (.normal v,{s with heap := t.heap})

theorem contrast (c : Caller) (strict : Bool) (outer inner : V) {text : Text}
    (ok : CheckedSource text) :
    let s := c.enter strict outer inner
    EvalResult.Performs engine true ⟨strict,false⟩ (.primitive (.text text)) s
      (.normal outer) s ∧
    EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text text)) s
      (.normal inner) s := by
  have parsed := source_iff.mpr ok
  constructor
  · exact EvalResult.Performs.complete (c := .normal outer) rfl rfl parsed
      (repack (global_read c strict outer inner) rfl)
  · apply EvalResult.Performs.complete (c := .normal inner) rfl rfl parsed
    cases strict <;> exact repack (local_read c _ outer inner) rfl

end JsProof.Test262.ChainEval
