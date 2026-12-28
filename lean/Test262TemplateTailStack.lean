import Test262TemplateTailNumber

/-!
Proper tail calls for two strict tagged return forms. The stack is an ordered list of execution contexts, not bytes or an Engine-specific native stack.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateTail
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open Compound.ArithmeticNumber (sum)
open Values.Binary64 (integer_bound pack_fields infinity signBit)

inductive Program where
  | member | factory
  deriving Lean.ToExpr, DecidableEq

/-- The source has one ordinary strict function body. Its return expression
is the tagged call itself. A getF() used to compute the tag occurs inside
the callee of that call, so it must return to the current activation. -/
inductive Position where
  | initial | lookup | tagged

def tail (strict : Bool) : Position → Bool
  | .tagged => strict
  | .initial | .lookup => false

theorem positions (strict : Bool) :
    tail strict .initial = false ∧ tail strict .lookup = false ∧
    tail strict .tagged = strict := ⟨rfl,rfl,rfl⟩

inductive Label where
  | driver | f | getF | older (n : Nat)
  deriving DecidableEq

abbrev Stack := List Label

inductive Action where
  | getFunction | getFactory | callFactory | returnFactory
  | getTemplate | subtract | release | enter

/-- Lookup and argument evaluation do not discard the current activation.
Release removes precisely that activation before entering its successor. -/
def transition : Action → Stack → Option Stack
  | .getFunction,.f::ks | .getFactory,.f::ks | .getTemplate,.f::ks
  | .subtract,.f::ks => some (.f::ks)
  | .callFactory,.f::ks => some (.getF::.f::ks)
  | .returnFactory,.getF::.f::ks => some (.f::ks)
  | .release,.f::ks => if tail true .tagged then some ks else none
  | .enter,ks => some (.f::ks)
  | _,_ => none

def stages : Program → List Action → List Action
  | .member,xs => .getFunction :: xs
  | .factory,xs => .getFactory :: .callFactory :: .returnFactory :: xs

def schedule (p : Program) := stages p [.getTemplate,.subtract,.release,.enter]

def perform : List Action → Stack → Option Stack
  | [],ks => some ks
  | a::as,ks => do perform as (← transition a ks)

theorem transfer (p : Program) (ks : Stack) :
    perform (schedule p) (.f::ks) = some (.f::ks) ∧
    perform (stages p [.getTemplate,.subtract,.release]) (.f::ks) = some ks :=
  by cases p <;> exact ⟨rfl,rfl⟩

/-- A bound on every intermediate stage, not just the endpoints. -/
inductive Within (bound : Nat) : List Action → Stack → Stack → Prop where
  | done : ks.length ≤ bound → Within bound [] ks ks
  | next : ks.length ≤ bound → transition a ks = some ys →
      Within bound as ys zs → Within bound (a :: as) ks zs

def Program.extra : Program → Nat
  | .member => 1
  | .factory => 2

theorem bounded (p : Program) (ks : Stack) :
    Within (ks.length + p.extra) (schedule p) (.f::ks) (.f::ks) := by
  cases p with
  | member =>
    have h : (Label.f::ks).length ≤ ks.length+1 := Nat.le_refl _
    exact .next h rfl (.next h rfl (.next h rfl (.next h rfl
      (.next (Nat.le_succ _) rfl (.done h)))))
  | factory =>
    have h : (Label.f::ks).length ≤ ks.length+2 := Nat.le_succ _
    have k : ks.length ≤ ks.length+2 := Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
    have peak : (Label.getF::Label.f::ks).length ≤ ks.length+2 := Nat.le_refl _
    exact .next h rfl (.next h rfl (.next peak rfl (.next h rfl (.next h rfl
      (.next h rfl (.next k rfl (.done h)))))))

theorem Within.executed (path : Within b steps ks zs) : perform steps ks = some zs := by
  induction path with
  | done => rfl
  | next _ run _ ih => exact repack run ih

end JsProof.Test262.TemplateTail
