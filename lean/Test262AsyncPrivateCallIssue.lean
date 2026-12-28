import Test262AsyncPrivateCallCall

/-!
Both new calls run synchronously before the script completes. The second constructor overwrites the reference to the first then-capability while retaining its pending reactions in the same FIFO.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPrivateCall
open Values (Text Datum Number)
open Classes.DecimalKeys (splitBind)
open Classes.Elements (lineEnd block)
open Objects (Key ObjectId)
open Classes (Address Store findSlot lookup install)
open Classes.PrivateGenerator (Table dispatch)

inductive Role where
  | field | first | second | outside
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Task where
  | unwrap (who : Role) (request : Nat)
  | compare (who : Role) (request target : Nat)
  | outside (target : Nat)
  | assimilate (target : Nat)
  | forward (target ignored : Nat)
  | report (target : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Ledger := Async.State Task
def undef : Async.Outcome := .fulfilled (.scalar .undef)

/-- Allocate a fresh response and then-capability per call. The async
method settles the response in the caller. An async generator return awaits
its operand first and only then resolves its one pending next request. -/
def issue (p : Program) (who : Role) (s : Ledger) : Option (Nat × Ledger) := do
  let req := s.fresh
  let result := s.fresh + 1
  let t := s.alloc.alloc
  let t ← if p.form.generatorBody then do
      let ready ← t.alloc.settle t.fresh (.fulfilled (.scalar p.result))
      ready.subscribe t.fresh (.unwrap who req)
    else t.settle req (.fulfilled (.scalar p.result))
  pure (result,← t.subscribe req (.compare who req result))

def finish (s : Ledger) (last : Nat) : Option Ledger :=
  s.alloc.subscribe last (.report s.fresh)

def chain (s : Ledger) (second : Nat) : Option Ledger := do
  let t ← s.alloc.subscribe second (.outside s.fresh)
  finish t s.fresh

structure Context where
  world : World
  c : ObjectId
  fn : ObjectId

def constructor (p : Program) (who : Role) (w : World) (s : Ledger) :
    Option (Context × Nat × Ledger) := do
  let (obj,w) ← create w
  let f ← constructorChecks w obj
  guard (p.form.generatorBody || named w f)
  let (promise,t) ← issue p who s
  guard (!p.form.generatorBody || named w f)
  pure (⟨w,obj,f⟩,promise,t)

def enterPair (p : Program) (w : World) : Option (Context × Ledger) := do
  let (first,_,s) ← constructor p .first w {}
  let (second,last,t) ← constructor p .second first.world s
  guard (first.c ≠ second.c)
  let f ← outerChecks second.world first.c second.c
  guard (f = first.fn ∧ f = second.fn)
  let ledger ← chain t last
  pure (⟨second.world,first.c,f⟩,ledger)

def enterField (p : Program) (w : World) : Option (Context × Ledger) := do
  let (obj,w) ← create w
  let fn ← fieldCall w obj
  let (last,t) ← issue p .field {}
  pure (⟨w,obj,fn⟩,← finish t last)

def enter (p : Program) : Option (Context × Ledger) := do
  let w ← start p.form.methodBody
  if p.form.methodBody then enterPair p w else enterField p w

def Issued (p : Program) (w : World) (ctx : Context) (s : Ledger) : Prop :=
  if p.form.methodBody then
    ∃ first a u second b t, constructor p .first w {} = some (first,a,u) ∧
      constructor p .second first.world u = some (second,b,t) ∧
      first.c ≠ second.c ∧ ctx.world = second.world ∧ ctx.c = first.c ∧
      ctx.fn = first.fn ∧ ctx.fn = second.fn ∧
      outerChecks second.world first.c second.c = some ctx.fn ∧
      chain t b = some s
  else
    create w = some (ctx.c,ctx.world) ∧ fieldCall ctx.world ctx.c = some ctx.fn ∧
    ∃ last t, issue p .field {} = some (last,t) ∧ finish t last = some s

theorem entered {p ctx s} (ok : enter p = some (ctx,s)) :
    ∃ w, start p.form.methodBody = some w ∧ Issued p w ctx s := by
  obtain ⟨w,began,ok⟩ := splitBind ok
  refine ⟨w,began,?_⟩
  unfold Issued
  split at ok
  next isMethod =>
    rw [ite_eq_left isMethod]
    obtain ⟨⟨first,a,u⟩,init,ok⟩ := splitBind ok
    obtain ⟨⟨second,b,t⟩,next,ok⟩ := splitBind ok
    obtain ⟨_,distinct,ok⟩ := splitBind ok
    obtain ⟨f,observed,ok⟩ := splitBind ok
    obtain ⟨_,same,ok⟩ := splitBind ok
    obtain ⟨_,endQueue,ok⟩ := splitBind ok
    cases ok
    exact ⟨first,a,u,second,b,t,init,next,guardTrue distinct,rfl,rfl,
      (guardTrue same).1,(guardTrue same).2,observed,endQueue⟩
  next isField =>
    rw [ite_eq_right isField]
    obtain ⟨⟨obj,w'⟩,made,ok⟩ := splitBind ok
    obtain ⟨fn,seen,ok⟩ := splitBind ok
    obtain ⟨⟨last,t⟩,started,ok⟩ := splitBind ok
    obtain ⟨_,finished,ok⟩ := splitBind ok
    cases ok
    exact ⟨made,seen,last,t,started,finished⟩

end JsProof.Test262.AsyncPrivateCall
