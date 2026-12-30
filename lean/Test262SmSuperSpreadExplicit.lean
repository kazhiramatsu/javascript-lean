import Test262SmSuperSpreadCtor

/-!
Explicit super evaluates the actual iterator after resolving the superclass and before constructing the base. Keep the original newTarget. Literal input and rest binding differ in their original argument list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSpread
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open Objects.Iteration

-- false is the array literal argument. true collects the incoming list in
-- a rest parameter. Both supply the allocated dense array to the body.
def arity (rest : Bool) := if rest then 0 else 1
def incoming (rest : Bool) (xs : List V) (i : Nat) : List V :=
  if rest then xs else [.object i]

inductive Bound : Bool → Store → List V → List V → Nat → Store → Prop
  | literal : Allocated h xs i t → Bound false h xs [.object i] i t
  | rest : Allocated h xs i t → Bound true h xs xs i t

theorem allocated_iff {h xs i t rest} :
    array h xs = some (i,t) ↔ Bound rest h xs (incoming rest xs i) i t := by
  rw [array_iff]
  constructor
  · intro hit
    cases rest
    · exact .literal hit
    · exact .rest hit
  · intro bound;cases bound with
    | literal hit => exact hit
    | rest hit => exact hit

def arguments (a n : Nat) : TargetSuper.Evaluate := fun s =>
  match spread s.heap a n with
  | none => (.error .outside,s)
  | some (vs,u) => (.ok vs,{s with heap:=u.heap})

def expand (p fn : Nat) (ns : List Nat) (h : Store) (a n : Nat) :
    Option (Nat × Store) := do
  guard (SmSuperOnce.linked fn p ⟨h,none⟩)
  let (vs,u) ← spread h a n
  builder true ns u.heap p vs fn

def Expanded (p fn : Nat) (ns : List Nat) (h : Store) (a n i : Nat) (t : Store) :=
  TargetSuper.parent fn ⟨h,none⟩ = (.ok p,⟨h,none⟩) ∧
  ∃ vs u, Spread h a n vs u ∧ Built true ns u.heap vs fn i t

theorem expand_iff {p fn ns h a n i t} :
    expand p fn ns h a n = some (i,t) ↔ Expanded p fn ns h a n i t := by
  constructor
  · intro ok
    obtain ⟨_,link,rest⟩ := unpack ok
    obtain ⟨⟨vs,u⟩,step,done⟩ := unpack rest
    exact ⟨SmSuperOnce.linked_iff.mp (guarded link),vs,u,spread_iff.mp step,build_iff.mp done⟩
  · rintro ⟨link,vs,u,step,done⟩
    refine repack (x:=()) ?_ ?_
    · rw [SmSuperOnce.linked_iff.mpr link];rfl
    exact repack (spread_iff.mpr step) (build_iff.mpr done)

theorem Expanded.called {p fn ns h a n i t} (call : Expanded p fn ns h a n i t) :
    TargetSuper.Ran fn p (arguments a n) (builder true ns) fn
      ⟨h,none⟩ (.normal i,⟨t,some i⟩) ∧
    ∃ vs u, Spread h a n vs u ∧ u.cursor.source = none ∧ Matches vs ns ∧
      Built true ns u.heap vs fn i t := by
  obtain ⟨look,vs,u,spreadRun,built⟩ := call
  have args : arguments a n ⟨h,none⟩ = (.ok vs,⟨u.heap,none⟩) := by
    unfold arguments;dsimp only;rw [spread_iff.mpr spreadRun]
  exact ⟨TargetSuper.super_enter look args rfl (build_iff.mpr built),vs,u,
    spreadRun,spreadRun.done,built.effects.1,built⟩

def step (p : Nat) (ns : List Nat) (h : Store) (x : Child) (rest : Bool) : Option Store := do
  let r ← define p h x.name (arity rest)
  let (a,b) ← array r (x.actuals.map num)
  let (i,t) ← expand p (h.nodes.length+1) ns b a x.actuals.length
  guard (SmSuperOnce.observe t i writes (flag true))
  pure t

def Step (p : Nat) (ns : List Nat) (h : Store) (x : Child) (rest : Bool) (t : Store) :=
  let xs := x.actuals.map num
  ∃ r a b i, Defined p h x.name (arity rest) r ∧ Bound rest r xs (incoming rest xs a) a b ∧
    Expanded p (h.nodes.length+1) ns b a x.actuals.length i t ∧
    SmSuperOnce.Observed t i writes (flag true)

theorem step_iff {p ns h x rest t} :
    step p ns h x rest = some t ↔ Step p ns h x rest t := by
  constructor
  · intro ok
    obtain ⟨r,decl,ok⟩ := unpack ok
    obtain ⟨⟨a,b⟩,arr,ok⟩ := unpack ok
    obtain ⟨⟨i,t⟩,ran,ok⟩ := unpack ok
    obtain ⟨_,read,eq⟩ := unpack ok
    cases eq
    exact ⟨r,a,b,i,define_iff.mp decl,allocated_iff.mp arr,expand_iff.mp ran,
      SmSuperOnce.observed_iff.mp (guarded read)⟩
  · rintro ⟨r,a,b,i,decl,arr,ran,read⟩
    refine repack (define_iff.mpr decl) ?_
    refine repack (allocated_iff.mpr arr) ?_
    refine repack (expand_iff.mpr ran) ?_
    dsimp only
    refine repack (x:=()) ?_ rfl
    rw [SmSuperOnce.observed_iff.mpr read];rfl

end JsProof.Test262.SmSuperSpread
