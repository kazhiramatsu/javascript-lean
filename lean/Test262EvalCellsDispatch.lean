import Test262EvalCellsLookup

/-!
Common variable-environment dispatch. Direct calls preserve their variable environment unless strict. An indirect sloppy call chooses the ordinary global. A strict call always uses a private frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalCells
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)
open Objects.Compound
open EvalPreflight (Destination)

inductive FunctionBody where
  | empty | identity | constant (n : Nat)
  deriving DecidableEq, Lean.ToExpr

def FunctionBody.arity : FunctionBody → Nat
  | .identity => 1
  | _ => 0

/-- Only the constant functions are actually invoked by these programs.
An identity body has arity one and is retained for typeof only. -/
def function (s : Store) (x : String) (body : FunctionBody) : V × Store :=
  let h := s.script.functions
  let (p,t) := h.fresh .plain {prototype := some GeneratorMeta.objectProto, properties :=
    [hidden "constructor" (.object (h.heap.nodes.length+1)) true]}
  let (i,w) := t.fresh .ordinary (fn GeneratorMeta.functionProto x body.arity [link p true])
  let returns := match body with
    | .constant n => (i,Literal.number n)::s.script.returns
    | _ => s.script.returns
  (.object i,{s with script := {s.script with functions := w,returns}})

theorem constant_callable (s : Store) (n : Nat) :
    let (v,t) := function s "f" (.constant n)
    AnnexEval.invoke t.script v = some (num n) :=
  AnnexEval.newly_callable s.script (.number n)

theorem function_frame (s : Store) (x b) :
    (function s x b).2.memory = s.memory ∧
    (function s x b).2.script.globals = s.script.globals :=
  ⟨rfl,rfl⟩

def code (name : String) (f : Option FunctionBody) : EvalPreflight.Name :=
  ⟨if f.isSome then .ordinary else .binding,name⟩

def gate (localCall direct strict : Bool) (s : Store) (name : String) (f : Option FunctionBody) :=
  EvalPreflight.preflight {inFunction := localCall} direct strict s.script.globals [code name f]

def destination (localCall direct strict : Bool) :=
  EvalPreflight.Scope.destination {inFunction := localCall} direct strict

theorem strict_destination (localCall direct) :
    destination localCall direct true = .privateEval := rfl

theorem sloppy_destination :
    destination true true false = .caller ∧
      destination false true false = .global ∧
      (∀ b, destination b false false = .global) := ⟨rfl,rfl,fun _ => rfl⟩

def initialBinding (d : Destination) (s : Store) (name : String) (v : Option V) : Option Store :=
  match d with
  | .privateEval => some (s.bind evalId name v)
  | .caller => some (s.bind localId name v)
  | .global => do
    let script ← match v with
      | none => EvalGlobal.declare s.script name true
      | some value => EvalGlobal.publish name s.script value
    pure {s with script}

def instantiate (d : Destination) (s : Store) (name : String) (f : Option FunctionBody) :=
  match f with
  | none => initialBinding d s name none
  | some body =>
    let (v,t) := function s name body
    initialBinding d t name (some v)

theorem global_frame {s name f t} (ok : instantiate .global s name f = some t) :
    t.memory = s.memory := by
  cases f <;> obtain ⟨_,_,done⟩ := unpack ok <;> cases done <;> rfl

theorem direct_var (s : Store) (name : String) :
    instantiate .caller s name none = some (s.bind localId name none) := rfl

theorem private_globals {s name f t} (ok : instantiate .privateEval s name f = some t) :
    t.script.globals = s.script.globals ∧ ∀ i x, i ≠ evalId →
      fetch ⟨i,x⟩ t.memory = fetch ⟨i,x⟩ s.memory := by
  suffices ∀ (u : Store) v i x, i ≠ evalId →
      fetch ⟨i,x⟩ (u.bind evalId name v).memory = fetch ⟨i,x⟩ u.memory by
    cases f with
    | none => cases ok; exact ⟨rfl,this s none⟩
    | some f => cases ok; exact ⟨rfl,this (function s name f).2 (some (function s name f).1)⟩
  intro u v i x ne
  have other : (⟨i,x⟩ : Location) ≠ ⟨evalId,name⟩ := fun eq => ne (congrArg Location.frame eq)
  change fetch _ (install _ _ _) = _
  rw [install]
  cases fetch ⟨evalId,name⟩ u.memory with
  | none => exact frame other ..
  | some prior =>
    cases v with
    | some _ => exact frame other ..
    | none => rfl

def owner : Destination → Env.Record
  | .privateEval => .frame evalId
  | .caller => localFrame
  | .global => root

def writeVar (s : Store) (d : Destination) (name : String) (v : V) : Option Store :=
  match d with
  | .global => s.publish name v
  | .caller => do pure {s with memory := ← assign ⟨localId,name⟩ v s.memory}
  | .privateEval => do pure {s with memory := ← assign ⟨evalId,name⟩ v s.memory}

theorem private_assignment {s name v t} (ok : writeVar s .privateEval name v = some t) :
    t.script = s.script ∧
      ∀ i x, i ≠ evalId → fetch ⟨i,x⟩ t.memory = fetch ⟨i,x⟩ s.memory := by
  obtain ⟨m,done,ok⟩ := unpack ok
  obtain ⟨c,prior,done⟩ := unpack done
  cases done
  cases ok
  exact ⟨rfl,fun _ _ ne => frame (fun eq => ne (congrArg Location.frame eq)) ..⟩

end JsProof.Test262.EvalCells
