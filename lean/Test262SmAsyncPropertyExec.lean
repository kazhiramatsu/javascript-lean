import Test262SmAsyncPropertyBind

/-!
Execute complete blocks in order. Every lexical environment is fresh, and leaving it preserves the shared heap. Each successful assertion exposes the evaluated value at that site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncProperty
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open GeneratorMeta (World fn unpack repack)
open FunctionNew (deny)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Expect where
  | number (n : Nat)
  | text (s : Text)
  | truth (b : Bool)
  deriving Repr, Lean.ToExpr

def Expect.value : Expect → V
  | .number n => num n
  | .text s => .primitive (.text s)
  | .truth b => flag b

inductive Cmd where
  | constant (x : Name) (n : Nat)
  | object (x : Name) (source : Literal)
  | unpack (bindings : List Binding) (source : Literal)
  | check (term : Term) (expected : Expect)
  deriving Repr, Lean.ToExpr

def Cmd.exec (h : World) : Cmd → Option World
  | .constant x n => h.bind x.id (num n)
  | .object x source => do
    let (i,t) ← source.make h
    t.bind x.id (.object i)
  | .unpack bs source => do
    let (i,t) ← source.make h
    unpackFields i bs t
  | .check term expected => do
    let v ← term.eval h
    guard (HarnessSelf.equal v expected.value)
    pure h

inductive Step : Cmd → World → World → Prop
  | constant {x : Name} {h : World} (bind : h.bind x.id (num n) = some t) :
      Step (.constant x n) h t
  | object {x : Name} {source : Literal} {u : World} (made : source.make h = some (i,u))
      (bind : u.bind x.id (.object i) = some t) :
      Step (.object x source) h t
  | unpack {source : Literal} (made : source.make h = some (i,u)) (bind : Bound i bs u t) :
      Step (.unpack bs source) h t
  | check {expected : Expect} (result : ValueOf h term expected.value) :
      Step (.check term expected) h h

theorem exec_iff : Cmd.exec h c = some t ↔ Step c h t := by
  constructor
  · cases c with
    | constant => exact Step.constant
    | object =>
      intro ok
      rw [Cmd.exec] at ok
      obtain ⟨⟨_,_⟩,made,bind⟩ := unpack ok
      exact .object made bind
    | unpack =>
      intro ok
      rw [Cmd.exec] at ok
      obtain ⟨⟨_,_⟩,made,bound⟩ := unpack ok
      exact .unpack made (unpack_iff.mp bound)
    | check term expected =>
      intro ok
      rw [Cmd.exec] at ok
      obtain ⟨v,value,ok⟩ := unpack ok
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases ok
      have same : v = expected.value := (HarnessSelf.same_iff _ _).mp (GeneratorMeta.guarded eq)
      rw [same] at value
      exact .check (eval_iff.mp value)
  · intro run
    cases run with
    | constant bind => exact bind
    | object made bind => rw [Cmd.exec];exact repack made bind
    | unpack made bound => rw [Cmd.exec];exact repack made (unpack_iff.mpr bound)
    | check result =>
      rw [Cmd.exec]
      refine repack (eval_iff.mpr result) ?_
      rw [(HarnessSelf.same_iff _ _).mpr rfl]; rfl

abbrev Block := List Cmd
abbrev Program := List Block

def block : Block → World → Option World
  | [],h => some h
  | x::xs,h => do block xs (← x.exec h)

inductive Steps : Block → World → World → Prop
  | nil : Steps [] h h
  | next (head : Step x h u) (tail : Steps xs u t) : Steps (x::xs) h t

theorem block_iff : block xs h = some t ↔ Steps xs h t := by
  constructor
  · induction xs generalizing h with
    | nil => intro ok;cases ok;exact .nil
    | cons _ _ ih =>
      intro ok
      rw [block] at ok
      obtain ⟨_,head,tail⟩ := unpack ok
      exact .next (exec_iff.mp head) (ih tail)
  · intro run
    induction run with
    | nil => rfl
    | next head _ ih => rw [block];exact repack (exec_iff.mpr head) ih

def leave (h : World) := {h with vars := []}

def run : Program → World → Option World
  | [],h => some h
  | b::bs,h => do run bs (leave (←block b h))

inductive Blocks : Program → World → World → Prop
  | nil : Blocks [] h h
  | next (head : Steps b h m) (rest : Blocks bs (leave m) t) : Blocks (b::bs) h t

theorem blocks_iff : run bs h = some t ↔ Blocks bs h t := by
  constructor
  · induction bs generalizing h with
    | nil => intro ok;cases ok;exact .nil
    | cons _ _ ih =>
      intro ok
      rw [run] at ok
      obtain ⟨_,head,tail⟩ := unpack ok
      exact .next (block_iff.mp head) (ih tail)
  · intro ok
    induction ok with
    | nil => rfl
    | next head _ ih => rw [run];exact repack (block_iff.mpr head) ih

theorem Blocks.closed (ok : Blocks p h t) (start : h.vars = []) : t.vars = [] := by
  induction ok with
  | nil => exact start
  | next _ _ ih => exact ih rfl

theorem Steps.test (ok : Steps xs h t) (atSite : Cmd.check e a ∈ xs) :
    ∃ m, ValueOf m e a.value := by
  induction ok with
  | nil => cases atSite
  | next head _ ih =>
    cases atSite with
    | head => cases head with | check result => exact ⟨_,result⟩
    | tail _ rest => exact ih rest

end JsProof.Test262.SmAsyncProperty
