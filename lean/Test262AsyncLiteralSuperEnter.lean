import Test262AsyncLiteralSuperRead

/-!
The synchronous prefix includes superclass dispatch, with a method acquired before the prototype link is changed. Its value is not compared before awaiting. All admitted text inputs share the same receiver and call order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncLiteralSuper
open Values (Text)
open LiteralSuper (Layout Store Frame Event)
open GeneratorMeta (unpack repack)

def pair (p : Program) : LiteralSuper.Pair :=
  {parentCode := .constant (.primitive (.text p.returned)),kind := .asyncMethod,
   target := {op := .method,parameter := p.parameter}}

def begin (strict : Bool) (p : Program) : Option (Layout × Frame × Store) := do
  let (l,h) ← LiteralSuper.build strict (pair p)
  let (.object id,t) ← LiteralSuper.plain h l.home (GeneratorMeta.key "method") | none
  guard (l.fn == id)
  pure (l,← LiteralSuper.frame t id l.home [],t)

def prefixRun (strict : Bool) (p : Program) : Option (Layout × Frame × Store × Text) := do
  let (l,f,h) ← begin strict p
  let (.primitive (.text s),t) ← LiteralSuper.runFrame f h | none
  pure (l,f,t,s)

def trace (l : Layout) : List Event :=
  [.evaluated l.home (.object l.home),.called l.baseFn (.object l.home) []]

structure Entered (p : Program) (l : Layout) (f : Frame) (t : Store) : Prop where
  method : f.id = l.fn
  home : f.home = l.home
  self : f.self = .object l.home
  field : f.kind = .asyncMethod
  timing : f.body.parameter = p.parameter
  called : t.extra.trace = trace l
  valid : t.extra.valid = true

set_option maxHeartbeats 1300000 in
theorem invoked (strict : Bool) (p : Program) :
    ∃ l f t, prefixRun strict p = some (l,f,t,p.returned) ∧ Entered p l f t := by
  obtain ⟨b,x,y⟩ := p
  cases b <;> exact ⟨_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem precise {strict p l f t s} (ok : prefixRun strict p = some (l,f,t,s)) :
    s = p.returned ∧ Entered p l f t := by
  obtain ⟨_,_,_,step,entered⟩ := invoked strict p
  rw [step] at ok
  cases ok
  exact ⟨rfl,entered⟩

theorem actual_frame {strict p l f t s} (ok : prefixRun strict p = some (l,f,t,s)) :
    ∃ h, begin strict p = some (l,f,h) ∧ LiteralSuper.runFrame f h =
      some (.primitive (.text s),t) := by
  obtain ⟨⟨q,k,u⟩,started,run⟩ := unpack ok
  obtain ⟨⟨v,w⟩,body,run⟩ := unpack run
  cases v with
  | primitive d =>
    cases d <;> cases run
    exact ⟨_,started,body⟩
  | _ => cases run

end JsProof.Test262.AsyncLiteralSuper
