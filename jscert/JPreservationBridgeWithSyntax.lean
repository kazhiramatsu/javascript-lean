import JPreservationBridgeStatefulFile
import JPreservationWithCompose

/-! A literal block under with ({}), alone or inside a one-shot loop.
    The scope is always reached and the transfer skips a parsed suffix.
    Only non-strict source can pass the modern reader. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar)
open JsProof.Test262.Completions.Flow (evaluation_grows)


structure Breakout where
  front : Arm
  inner : Arm
  jump : Jump
  tail : Arm

inductive Body where
  | plain (a : Arm)
  | once (b : Breakout)

def prefixTokens : List Lexeme := [.word "with",.lp,.lc,.rc,.rp]

def Breakout.spelling (b : Breakout) : List Lexeme :=
  [.word "do",.lc] ++ words b.front ++ prefixTokens ++ b.jump.source b.inner ++
    words b.tail ++ [.rc,.word "while",.lp,.word "false",.rp]

def Breakout.items (b : Breakout) :=
  values b.front ++ [Statement.withEmpty (b.jump.body b.inner)] ++ values b.tail

def Breakout.code (b : Breakout) :=
  Sequence.block (terms b.front ++ [WithStmt.command (b.jump.branch b.inner)] ++ terms b.tail)

def Breakout.term (b : Breakout) (labels : T) :=
  PostLoop.loop labels (Branch.literal false).val b.code

def Breakout.old (b : Breakout) := (output b.inner).or (output b.front)
def Breakout.current (b : Breakout) := (output b.inner).getD .undef
def Breakout.events (b : Breakout) : List Event :=
  match b.jump with
  | .stop => []
  | .more => [.test false]

def Body.component : Body → Component
  | .plain a =>
    ⟨prefixTokens ++ braces a,false,.withEmpty (statements a),
     WithStmt.command (block a),WithStmt.command (block a),output a,(output a).getD .undef,[]⟩
  | .once b =>
    ⟨b.spelling,true,.once [] (.block b.items),b.term nilV,b.term Loop.plain,b.old,b.current,b.events⟩

theorem prepared (strict : Bool) {body : T} (ready : Posted.Prepared strict body) :
    Posted.Prepared strict (WithStmt.command body) := by
  obtain ⟨same,no⟩ := ready
  simp [Posted.Prepared,WithStmt.command,WithStmt.literal_eq,annotate,collectVars,
    nilV,atom,same,no]

theorem Breakout.layout (b : Breakout) (strict : Bool) :
    Posted.Prepared strict b.code := by
  obtain ⟨same,no⟩ := prepared strict (b.jump.branch_info b.inner strict)
  obtain ⟨head,first⟩ := terms_info b.front strict
  obtain ⟨tail,endList⟩ := terms_info b.tail strict
  simp [Posted.Prepared,code,Sequence.block,ls,annotate,collectVars,head,tail,same,no,first,endList]

theorem Body.info (p : Body) (strict : Bool) :
    annotate (flag strict) [] p.component.raw = p.component.code ∧ collectVars p.component.code = [] := by
  cases p with
  | plain a => exact prepared strict (block_info a strict)
  | once b =>
    obtain ⟨same,no⟩ := b.layout strict
    unfold flag at same
    simp [component,Breakout.term,PostLoop.loop,Global.literal_shape,Loop.plain,nilV,ls,
      emptyLab,atom,annotate,collectVars,same,no,flag]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.WithScopes
