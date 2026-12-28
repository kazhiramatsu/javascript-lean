import Test262EvalStrictnessInner

/-!
Two routes to ReferenceError, and three indirect eval calls with live global effects. Every assertion reads the actual post-call value before the next call. Assignment to an unresolvable reference throws before creation in strict code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalStrictness
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open AnnexEval (State)
open EvalResult (Site Engine)

def errWorld : State :=
  { start with globals := {properties := [(key "err",.data .undef true true false)]} }

def afterBlock := (privateFrame errWorld).state

def saveCaught (s : State) (error : V) : Option State := do
  let g ← AnnexEval.overwrite s.globals "err" error
  pure {s with globals := g}

def caught : State :=
  {(reference afterBlock).2 with globals :=
    {properties := [(key "err",.data (reference afterBlock).1 true true false)]}}

def checkCaught (s : State) : Option Bool := do
  let e ← AnnexEval.own s.globals "err"
  let actual ← inherited e s
  pure (Properties.same actual (.object ctor))

theorem unbound :
    afterBlock.globals.own (key "f") = none ∧
    readF afterBlock = some (throwMissing afterBlock) ∧
    saveCaught (reference afterBlock).2 (reference afterBlock).1 = some caught ∧
    checkCaught caught = some true ∧
    caught.globals.own (key "f") = none ∧
    caught.globals.own (key "err") = some (.data (reference afterBlock).1 true true false) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

structure BlockRun (site : Site) (text : Text) (position : Place) (flag : Bool) : Prop where
  strictCode : site.strict flag = true
  decoded : Recovered text ⟨flag,.declare position⟩
  nested : invoke site text errWorld =
    some (EvalResult.transfer (Place.raw flag position),afterBlock)
  localFunction : AnnexEval.invoke afterBlock (privateFrame errWorld).localF = some .undef
  outside : afterBlock.globals.own (key "f") = none
  raised : readF afterBlock = some (throwMissing afterBlock)
  handler : saveCaught (reference afterBlock).2 (reference afterBlock).1 = some caught
  result : checkCaught caught = some true
  descriptor : caught.globals.own (key "err") = some (.data (reference afterBlock).1 true true false)

theorem scope {site : Site} {text position flag}
    (read : readBody text = some ⟨flag,.declare position⟩)
    (strict : site.strict flag = true) : BlockRun site text position flag := by
  obtain ⟨missing,raised,saved,checked,_,desc⟩ := unbound
  have code := (selected errWorld flag position)
  refine ⟨strict,recovered read,?_,code.2.1,missing,raised,saved,checked,desc⟩
  apply invoke_iff.mpr
  refine ⟨_,_,read,recovered read,?_,rfl⟩
  change evaluate _ (site.strict flag) _ _ = _
  rw [strict]
  exact code.1

structure StrictWrite (caller : Bool) (text : Text) : Prop where
  decoded : Recovered text ⟨true,.assign⟩
  rejected : invoke ⟨caller,true⟩ text start = some (throwMissing start)
  inheritedCtor : inherited (reference start).1 (reference start).2 = some (.object ctor)
  missing : (reference start).2.globals.own (key "unresolvable") = none

theorem strictWrite {text} (read : readBody text = some ⟨true,.assign⟩) (caller : Bool) :
    StrictWrite caller text := by
  refine ⟨recovered read,?_,inherited_reference (s := start) intrinsic.2.1,rfl⟩
  apply invoke_iff.mpr
  refine ⟨_,.thrown (reference start).1,read,recovered read,?_,rfl⟩
  cases caller <;> rfl

def countWorld (n : Nat) : State :=
  { start with globals := {properties := [(key "count",.data (num n) true true false)]} }

def countAt (s : State) (n : Nat) :=
  s.globals.own (key "count") = some (.data (num n) true true false)

theorem advanceCount :
    ∃ a b c,
      evaluate false false ⟨false,.count .reserved⟩ (countWorld 0) = some (.normal (num 1),a) ∧
      evaluate false false ⟨false,.count .objectEnv⟩ a = some (.normal (num 2),b) ∧
      evaluate false false ⟨false,.count .missing⟩ b = some (.normal (num 3),c) ∧
      countAt a 1 ∧ countAt b 2 ∧ countAt c 3 ∧
      c.globals.own (key "static") = some (.fresh .undef) ∧
      c.globals.own (key "unresolvable") = some (.fresh (.primitive .null)) :=
  ⟨_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Increment where
  text : Text
  expected : Nat
  deriving Lean.ToExpr

def Increment.hits (item : Increment) (first : Before) (n : Nat) :=
  readBody item.text = some ⟨false,.count first⟩ ∧ item.expected = n

def Increment.observed (s : State) (item : Increment) : Option Bool := do
  let v ← AnnexEval.own s.globals "count"
  pure (Properties.same v (num item.expected))

theorem sawCounter {item : Increment} {k s n} (hit : item.hits k n) (present : countAt s n) :
    Increment.observed s item = some true := by
  have h : AnnexEval.own s.globals "count" = some (num n) := by
    rw [AnnexEval.own,present]; rfl
  rw [Increment.observed,h,hit.2]
  exact congrArg some ((Properties.same_iff _ _).mpr rfl)

def CountRun (caller : Bool) (x y z : Increment) :=
  ∃ a b c,
    invoke ⟨caller,false⟩ x.text (countWorld 0) = some (.normal (num 1),a) ∧
    Increment.observed a x = some true ∧
    invoke ⟨caller,false⟩ y.text a = some (.normal (num 2),b) ∧
    Increment.observed b y = some true ∧
    invoke ⟨caller,false⟩ z.text b = some (.normal (num 3),c) ∧
    Increment.observed c z = some true ∧ countAt c 3 ∧
    c.globals.own (key "static") = some (.fresh .undef) ∧
    c.globals.own (key "unresolvable") = some (.fresh (.primitive .null))

theorem ordered {x y z : Increment} (first : x.hits .reserved 1)
    (second : y.hits .objectEnv 2) (third : z.hits .missing 3) (caller : Bool) :
    CountRun caller x y z := by
  obtain ⟨a,b,c,r1,r2,r3,p,q,r,st,missing⟩ := advanceCount
  exact ⟨a,b,c,
    invoke_iff.mpr ⟨_,_,first.1,recovered first.1,r1,rfl⟩,sawCounter first p,
    invoke_iff.mpr ⟨_,_,second.1,recovered second.1,r2,rfl⟩,sawCounter second q,
    invoke_iff.mpr ⟨_,_,third.1,recovered third.1,r3,rfl⟩,sawCounter third r,r,st,missing⟩

end JsProof.Test262.EvalStrictness
