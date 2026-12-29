import Test262AnnexBarrier
import Test262AnnexScriptKeep
import Test262AnnexRealmTransfer
import ObjectTag
import ObjectArgumentsSelection

/-!
Edition 16 B.3.2.1 step 29.a.ii.2 excludes the special name arguments from creation. Step 29.a.ii.3 still publishes into the existing arguments binding unless parameterNames contains the name. In this grammar no actual argument is supplied to a procedure with implicit arguments, so its parameter map has no live entries. The pristine arguments object and Object.prototype lack @@toStringTag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexLocal
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open LexicalInit (Store reserve install initialized)


open GeneratorMeta (World objectProto)

inductive Params where
  | empty | omitted | rest
  deriving Lean.ToExpr

def Params.formals : Params → List String
  | .empty => []
  | .omitted => ["x"]
  | .rest => ["_"]

def Params.mapped : Params → Bool
  | .rest => false
  | _ => true

theorem no_mapping (kind : Params) (i) :
    (kind.mapped && Objects.Arguments.Selection.linked false 0 kind.formals i) = false := by
  rw [Objects.Arguments.Selection.linked,ite_eq_left (by simp)]
  cases kind <;> rfl

def argumentsObject := Objects.Arguments.visible objectProto []

def tag : Option V := do
  let none := argumentsObject.own Objects.Tagging.tagKey | none
  let proto ← GeneratorMeta.intrinsicHeap.node objectProto
  let none := proto.own Objects.Tagging.tagKey | none
  pure (Objects.Tagging.render (Objects.Tagging.builtin false {arguments := true}) .undef)

theorem tagged :
    argumentsObject.own Objects.Assign.lengthKey = some (Objects.Arguments.size 0) ∧
    tag = some (str "[object Arguments]") := ⟨rfl,rfl⟩

def named (s : State) (name : String) : Nat × State :=
  let (i,t) := s.functions.ordinary name
  (i,{s with functions := t,returns := (i,.undef)::s.returns})

theorem callable (s : State) (name : String) :
    let (i,t) := named s name
    invoke t (.object i) = some .undef ∧ t.functions.typeof (.object i) = "function" := by
  have role : (named s name).2.functions.role (named s name).1 = .ordinary := by
    dsimp only [named,World.ordinary,World.fresh,World.role,World.mark]
    rw [GeneratorMeta.slot,ite_eq_left rfl]
  dsimp only
  rw [invoke,role,World.typeof,role]
  dsimp only [named]
  rw [AnnexEval.lookup,ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

def cell (i : Nat) (s : Store) : Option V := do
  let some ⟨_,.initialized v⟩ := LexicalInit.lookup i s | none
  pure v

/-- Assignment to an initialized mutable binding in a projected declarative record. -/
def assign (i : Nat) (v : V) (s : Store) : Option Store := do
  let some ⟨false,.initialized _⟩ := LexicalInit.lookup i s | none
  pure (initialized i false v s)

theorem assigned (i x y s) :
    assign i y (initialized i false x s) = some (initialized i false y (initialized i false x s)) ∧
    cell i (initialized i false y s) = some y := by
  rw [assign,LexicalInit.own,cell,LexicalInit.own]
  exact ⟨rfl,rfl⟩

/-- The arguments object or explicit parameter already occupies site zero.
The block's distinct lexical binding occupies site one. -/
def enterArguments (v : V) (s : State) : Option (V × V × V × State) := do
  let before ← install 0 v (reserve 0 false [])
  let (i,t) := named s "arguments"
  let inner ← install 1 (.object i) (reserve 1 false before)
  let lexical ← cell 1 inner
  let a ← invoke t lexical
  let after ← assign 0 lexical before
  let b ← invoke t (← cell 1 inner)
  pure (a,b,← cell 0 after,t)

theorem implicit_published (v s) :
    let (i,t) := named s "arguments"
    enterArguments v s = some (.undef,.undef,.object i,t) ∧
    t.functions.typeof (.object i) = "function" := by
  have ok := callable s "arguments"
  dsimp only at ok ⊢
  change (do
    let a ← invoke (named s "arguments").2 (.object (named s "arguments").1)
    let b ← invoke (named s "arguments").2 (.object (named s "arguments").1)
    pure (a,b,Objects.Value.object (named s "arguments").1,(named s "arguments").2)) = _ ∧ _
  rw [ok.1]
  exact ⟨rfl,ok.2⟩

def parameter (v : V) (s : State) : Option (V × V × State) := do
  let before ← install 0 v (reserve 0 false [])
  let (i,t) := named s "arguments"
  let _inner ← install 1 (.object i) (reserve 1 false before)
  pure (← cell 0 before,← cell 0 before,t)

theorem retained (v s) : parameter v s = some (v,v,(named s "arguments").2) := rfl

def calls (params : Params) (s : State) : Option (List V × State) := do
  let none := (params.formals.find? (· == "arguments")) | none
  let (id,h) := s.functions.fresh .plain argumentsObject
  let first ← tag
  let (a,b,v,t) ← enterArguments (.object id) {s with functions := h}
  pure ([first,a,b,str (t.functions.typeof v)],t)

theorem four (kind : Params) (s : State) :
    let h := (s.functions.fresh .plain argumentsObject).2
    calls kind s = some ([str "[object Arguments]",.undef,.undef,str "function"],
      (named {s with functions := h} "arguments").2) := by
  let v := s.functions.fresh .plain argumentsObject
  have first := implicit_published (.object v.1) {s with functions := v.2}
  have distinct : kind.formals.find? (· == "arguments") = none := by cases kind <;> rfl
  rw [calls,distinct]
  dsimp only at first ⊢
  rw [tagged.2,first.1]
  exact congrArg (fun x => some ([str "[object Arguments]",.undef,.undef,str x],
      (named {s with functions := v.2} "arguments").2)) first.2

end JsProof.Test262.AnnexLocal
