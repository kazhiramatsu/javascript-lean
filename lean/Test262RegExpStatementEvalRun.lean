import Test262RegExpStatementEvalEngine
import Test262RegExpBirthCreate

/-! Reserve both global cells. Resolve the intrinsic eval in that
actual environment. Keep the eval result through both writes and
read both bindings back after the final assignment. Neither var
initializer supplies a value for the enclosing StatementList. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpStatementEval
open Objects
open Values (Text)
open StringScripts (World getter)
open StringFlags (Realm)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpQuote (evalRef initial)
open RegExpMatch (Lookup resolve Resolved resolved)
open BlockAbrupt (follow empty_fills)
open TryFlow (Action)

structure Program where
  target : String
  input : Text
  other : String
  value : Nat
  deriving Lean.ToExpr

def Program.number (p : Program) : Objects.Value := .primitive (.number (.ofNat p.value))

def Program.reads (p : Program) (i : ObjectId) : List Lookup :=
  [⟨globalId,key p.target,.object i⟩,⟨globalId,key p.other,p.number⟩]

def run (p : Program) : Option (ObjectId × Realm) := do
  let a ← GlobalVar.introduce globalId initial (key p.target)
  let h ← GlobalVar.introduce globalId a (key p.other)
  if evalRef.check h then
    let (i,r) ← call p.input h
    if i ≠ globalId then
      let u ← GlobalVar.place globalId r.heap (key p.target) (.object i)
      let t ← GlobalVar.place globalId u (key p.other) p.number
      if resolve t (p.reads i) then return (i,{r with heap := t}) else none
    else none
  else none

def initializers (p : Program) : RegExpStatement.Act := fun h => do
  let (i,r) ← call p.input h
  let u ← GlobalVar.place globalId r.heap (key p.target) (.object i)
  let t ← GlobalVar.place globalId u (key p.other) p.number
  return (.normal none,t)

structure Finished (p : Program) (i : ObjectId) (z : Realm) : Prop where
  result : z.heap.node i = some StringFlags.literal
  flags : ∃ body, readScript p.input = some body ∧
    StringFlags.original z.scope i = some body.pattern.code
  readback : Resolved z.heap (p.reads i)
  actions : ∃ a h r u,
    (∀ strict, GlobalVar.Introduced globalId strict initial (key p.target) a) ∧
    (∀ strict, GlobalVar.Introduced globalId strict a (key p.other) h) ∧
    evalRef.Read h ∧ Performed p.input h i r ∧
    (∀ strict, GlobalVar.Placed globalId getter strict r.heap (key p.target) (.object i) u) ∧
    (∀ strict, GlobalVar.Placed globalId getter strict u (key p.other) p.number z.heap) ∧
    initializers p h = some (.normal none,z.heap) ∧
    follow (RegExpStatement.directive true) (initializers p) h =
      some (.normal (some (GeneratorMeta.str "use strict")),z.heap)

theorem finished (ok : run p = some (i,z)) : Finished p i z := by
  obtain ⟨a,left,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,right,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next lookup =>
    obtain ⟨⟨j,r⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
    dsimp only at rest
    split at rest
    next ne =>
      obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨t,second,last⟩ := Assign.bind_some_iff.mp rest
      split at last
      next reads =>
        cases last
        have complete : initializers p h = some (.normal none,t) := by
          rw [initializers,called]
          exact Assign.bind_some_iff.mpr ⟨_,rfl,Assign.bind_some_iff.mpr
            ⟨_,first,Assign.bind_some_iff.mpr ⟨_,second,rfl⟩⟩⟩
        have performedCall := performed called
        obtain ⟨body,parsed,spec,_⟩ := performedCall
        obtain ⟨node,flags⟩ := RegExpStatement.fresh_literal spec
        have live := (RegExpBirth.place_frame second ne).trans
          ((RegExpBirth.place_frame first ne).trans node)
        exact ⟨live,⟨body,parsed,flags⟩,resolved reads,a,h,r,u,GlobalVar.introduced left,
          GlobalVar.introduced right,Lookup.read lookup,performed called,
          GlobalVar.placed getter first,GlobalVar.placed getter second,complete,
          empty_fills (a := RegExpStatement.directive true) rfl complete⟩
      next => cases last
    next => cases rest
  next => cases rest

def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ i r, Finished p i r

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some pair =>
    obtain ⟨i,r⟩ := pair
    exact ⟨i,r,finished hit⟩

end JsProof.Test262.RegExpStatementEval
