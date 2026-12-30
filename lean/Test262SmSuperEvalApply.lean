import Test262SmSuperEvalAction

/-!
Super resolves the method with the derived receiver before evaluating arguments. Only a matching argument list can reach the increment. The shadowed method throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)

namespace Drive
def values (a : Args) : List V := [num a.a,num a.b,num a.c]

def invoke (p : Exercise) (args : List V) (h : Store) (f actual : V) : Option (Outcome Unit V) :=
  match f,actual with
  | .object 10,.object 23 => do
    let u ← write h "methodCalled" (flag true)
    guard (args = values p.claims)
    pure (.normal .undef,u)
  | .object 15,_ => some (.throwValue (text p.failM),h)
  | _,_ => none

theorem inherited (xs) :
    SmSuperHome.Dispatch (cleared xs) 13 8 "method" 10 recv :=
  SmSuperHome.dispatch (o:=h8) (a:=base3) rfl rfl rfl rfl _

theorem invokeBase (p : Exercise) (xs) :
    invoke p (values p.claims) (cleared xs) (.object 10) recv = some (.normal .undef,marked xs) := by
  change (do
    let u ← write (cleared xs) "methodCalled" (flag true)
    guard (values p.claims = values p.claims)
    pure (.normal .undef,u) : Option (Outcome Unit V)) = _
  exact repack (x:=marked xs) rfl (repack (x:=()) (SmSuperDelete.held rfl) rfl)

def sequence (p : Exercise) (scope : Scope) (arg : Store → V → V → Option (Outcome Unit V)) :
    Expression Unit :=
  fun h => Objects.Compound.chain (SuperRef.call hooks scope.home (constant (.object scope.self))
    (constant (str "method")) arg h) fun _ t => Update.run (update p scope) post t

def body (p : Exercise) : Body := fun scope cmd =>
  match cmd with
  | .drive a => sequence p scope (invoke p (values a))
  | _ => fun _ => none

theorem onward {h : Store} {x} (f : V → Store → Option (Outcome Unit V)) :
    Objects.Compound.chain (some (.normal x,h)) f = f x h := rfl

theorem order {p xs ys arg}
    (called : arg (cleared xs) (.object 10 : V) recv = some (Completion.normal (.undef : V),marked ys)) :
    sequence p owner arg (cleared xs) = some (.normal (num 0),last ys) := by
  change Objects.Compound.chain
    (SuperRef.call hooks 13 (constant recv) (constant (str "method")) arg (cleared xs)) _ = _
  rw [(inherited xs).call arg,called]
  rw [onward]
  exact Update.run_iff.mpr (changed p ys).operation

structure Path (p : Exercise) (xs : List Object) : Prop where
  inherited : SmSuperHome.Dispatch (cleared xs) 13 8 "method" 10 recv
  shadow : Get deny (cleared xs) 23 (key "method") recv 2 (.normal (.object 15),cleared xs)
  rejected : ∀ args, invoke p args (cleared xs) (.object 15) recv =
    some (.throwValue (text p.failM),cleared xs)
  selected : invoke p (values p.claims) (cleared xs) (.object 10) recv =
    some (.normal .undef,marked xs)
  effects : Changed p xs
  result : body p owner (.drive p.claims) (cleared xs) = some (.normal (num 0),last xs)

theorem path (p : Exercise) (xs) : Path p xs :=
  ⟨inherited xs,get_iff.mpr rfl,fun _ => rfl,invokeBase p xs,changed p xs,
    order (arg:=invoke p (values p.claims)) (invokeBase p xs)⟩

end Drive

end JsProof.Test262.SmSuperEval
