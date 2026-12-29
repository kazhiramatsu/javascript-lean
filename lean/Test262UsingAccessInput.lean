import Test262UsingOrderStart

/-!
Ordinary object literals with a method, or a getter returning the method. A getter that returns null is distinguished from one returning undefined until GetMethod performs the nullish conversion. The optional inner function affects scope only and never receives a resource as an argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

inductive Outcome where
  | nullish (undef : Bool)
  | method
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Body where
  | write (viaGetter : Bool)
  | identity
  | empty
  deriving Repr, DecidableEq, Lean.ToExpr

def Body.code : Body → ResourceEffect.Body
  | .write _ => .mark (some .self)
  | .identity | .empty => .result .undef

inductive Subject where
  | single (symbol : Family) (async : Bool) (body : Body)
  | counted (symbol : Family)
  | double (first : Outcome) (labelA labelB : Text)
  deriving Lean.ToExpr, Repr

def countName : Family → String
  | .sync => "disposeReadCount"
  | .async => "asyncDisposeReadCount"

def Subject.stored : Subject → Family
  | .single k .. | .counted k => k
  | .double .method .. => .async
  | .double (.nullish _) .. => .sync

def Subject.member : Subject → ResourceEffect.Literal
  | .single k a b =>
    let code : ResourceEffect.Code := ⟨a,b.code⟩
    let field := if b = .empty then none else some ("disposed",flag false)
    if b = .write true then ⟨field,[.getter k ⟨.none,some code⟩]⟩
    else ⟨field,[.method k code]⟩
  | .counted k =>
    let c : ResourceEffect.Code := ⟨decide (k = .async),.result .undef⟩
    ⟨some (countName k,num 0),[.getter k ⟨.count,some c⟩]⟩
  | .double x l r =>
    let code : ResourceEffect.Code := ⟨true,.result .undef⟩
    let result := if x = .method then some code else none
    ⟨none,[.getter .async ⟨.log l,result⟩,
      .getter .sync ⟨.log r,some ⟨false,.result .undef⟩⟩]⟩

inductive Observation where
  | before
  | empty
  | changed (expected : Bool)
  | times (expected : Nat)
  | order (expected : List Text)
  deriving Lean.ToExpr, Repr

structure Program where
  async : Bool
  functionScope : Bool
  subject : Subject
  test : Observation
  deriving Repr, Lean.ToExpr

def Program.mode (p : Program) : Nat :=
  if p.async then
    match p.test with
    | .order .. => 2
    | _ => 1
  else 0

def Program.preparation (p : Program) : List ResourceEffect.Op :=
  let intro : ResourceEffect.Op := .variableDef "resource" (.init (.fresh p.subject.member))
  match p.subject with
  | .double .. => [.variableDef "order" .array,intro]
  | _ => [intro]

def Program.isReceiver (p : Program) : Bool :=
  match p.test with
  | .before => true
  | _ => false

def Program.after (p : Program) : List ResourceEffect.Op :=
  match p.test with
  | .before | .empty => []
  | .changed b => [.same (.read "resource" [key "disposed"]) (.constant (flag b))]
  | .times n =>
    [.same (.read "resource" [key (countName p.subject.stored)]) (.constant (num n))]
  | .order xs =>
    [.compare true "order" (xs.map fun txt => .constant (.primitive (.text txt)))]

def Program.shape (p : Program) : Bool :=
  let regular := !p.functionScope || !p.async
  let normal := match p.subject,p.test with
    | .single _ _ .identity,.before
    | .single _ _ (.write _),.changed _
    | .single _ _ .empty,.empty
    | .counted _,.times _
    | .double ..,.order _ => true
    | _,_ => false
  regular && normal
end JsProof.Test262.UsingAccess
