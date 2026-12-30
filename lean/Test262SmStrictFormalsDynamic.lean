import Test262SmStrictFormalsRead
import Test262FunctionNewRealm

/-!
The ordinary constructor first converts actual strings and joins the parameter texts with a comma. The caller mode affects the eval source but never determines the generated function's strictness. The error path allocates no target. Normal creation allocates a fresh function and its prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictFormals
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)
open SmStrictSyntax (Shape Request Probe Decoded analyze mode prologue)
open Negative.Bindings (Parameter Definition boundNames arity CorrectArity simple simple_iff Simple distinct_iff signatureOk Signature)

open SmStrictSyntax (tokens Spelled spelled block identity)
open GeneratorMeta (repack)

-- Conversion is the identity for the literal strings in this production.
theorem arguments (args : List Text) :
    DynamicFunction.visit identity () args = some (.ok args,()) := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    rw [DynamicFunction.visit]
    exact repack (x:= (.ok x,())) rfl (repack ih rfl)

theorem assembled (args : List Text) :
    DynamicFunction.Prepared identity identity () args
      (.ok (DynamicFunction.separate args),()) :=
  DynamicFunction.prepare_iff.mp (repack (arguments args) (repack (arguments args) rfl))

def generated (args : List Text) : Option Form := do
  let src := DynamicFunction.separate args
  let (ps,[]) ← parameters (src.parameters.length+1) (← tokens src.parameters) | none
  let (own,[]) ← body (← tokens (block src.body)) | none
  pure ⟨false,own,.function,none,ps⟩

def Parsed (args : List Text) (f : Form) :=
  let src := DynamicFunction.separate args
  DynamicFunction.Prepared identity identity () args (.ok src,()) ∧
    ∃ a b, Spelled src.parameters a ∧ Spelled (block src.body) b ∧
      parameters (src.parameters.length+1) a = some (f.parameters,[]) ∧
      body b = some (f.own,[]) ∧ f.kind = .function ∧ f.name = none ∧ f.inherited = false

theorem generated_source {args f} (hit : generated args = some f) : Parsed args f := by
  unfold generated at hit
  obtain ⟨a,lexA,rest⟩ := unpack hit
  obtain ⟨⟨xs,_|_⟩,head,rest⟩ := unpack rest
  · obtain ⟨b,lexB,rest⟩ := unpack rest
    obtain ⟨⟨own,_|_⟩,statement,rest⟩ := unpack rest
    · cases rest
      exact ⟨assembled _,a,b,spelled lexA,spelled lexB,head,statement,rfl,rfl,rfl⟩
    · cases rest
  · cases rest

abbrev Store := FunctionNew.Store

def create (f : Form) (h : Store) : EvalResult.Completion × Store :=
  if f.invalid then (.syntaxError,h)
  else
    let (i,t) := FunctionNew.ordinary h "anonymous" f.parameters.length
    (.normal (.object i),t)

def Created (f : Form) (h : Store) (c : EvalResult.Completion) (t : Store) :=
  let p := h.nodes.length
  (¬ f.Legal ∧ c = .syntaxError ∧ t = h) ∨
    (f.Legal ∧ ∃ i,
      c = .normal (.object i) ∧ i = p+1 ∧ h.node p = none ∧ h.node i = none ∧
      t.node p = some (FunctionNew.ordinaryPrototype i) ∧
      t.node i = some (FunctionNew.ordinaryFunction "anonymous" f.parameters.length p) ∧
      ∀ j o, h.node j = some o → t.node j = some o)

theorem created (f : Form) (h : Store) : Created f h (create f h).1 (create f h).2 := by
  unfold create
  cases e : f.invalid with
  | true =>
    exact Or.inl ⟨(fun ok => Bool.noConfusion (e.symm.trans ((legal_iff f).mpr ok))),rfl,rfl⟩
  | false =>
    obtain ⟨eq,pfresh,fresh,proto,fn,old,_⟩ :=
      FunctionNew.pair h "anonymous" f.parameters.length
    exact Or.inr ⟨(legal_iff f).mp e,_,rfl,eq,pfresh,fresh,proto,fn,old⟩

def engine : EvalResult.Engine Dynamic Store where
  parse s := (analyze dynamic s).map (fun x => .body x.directive x)
  eval _ _ x h := do pure (create (← generated x.args) h)

def site : EvalResult.Site := ⟨false,true⟩

def Executed (src : Text) (x : Dynamic) (f : Form) (h : Store) :=
  let (c,t) := create f h
  generated x.args = some f ∧ EvalResult.Performs engine true site (.primitive (.text src)) h c t ∧ Created f h c t

theorem executed {src x f} (code : Decoded dynamic src x) (made : generated x.args = some f)
    (h : Store) : Executed src x f h := by
  have code' : engine.parse src = some (.body x.directive x) := by
    change (analyze dynamic src).map _ = _
    rw [SmStrictSyntax.decoded_iff.mpr code];rfl
  have run : engine.eval site.direct (site.strict x.directive) x h = some (create f h) := by
    change (generated x.args).bind _ = _
    rw [made];rfl
  refine ⟨made,?_,created _ _⟩
  have ok := EvalResult.Performs.complete (site:=site) (text:=src) (arg:=.primitive (.text src))
    (c:=(create f h).1) (t:=(create f h).2) rfl (show true = true from rfl) code' run
  have transfer : EvalResult.transfer (create f h).1 = (create f h).1 := by
    unfold create
    cases f.invalid <;> rfl
  rw [transfer] at ok
  exact ok

theorem does_not_inherit (x : Dynamic) (h : Store) (direct a b : Bool) :
    engine.eval direct a x h = engine.eval direct b x h := rfl

end JsProof.Test262.SmStrictFormals
