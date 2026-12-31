import Test262SmTypedAccessorRealm
import Test262SmTypedShell

/-!
Getter.call on array views constructed in a fresh realm. Wrapper names still select native foreign constructors. The chosen getter stays fixed throughout all twenty iterations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedAccessor
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)

open SmTypedShell (Ctor Group roster)


open SmTypedSet (live config)
open TypedArrayInstances (Getter)
open TypedArrayStates (invoke_route)
open SmTypedShell (realm)

def base (e : Element) (n : Nat) := (config e n).store (live e n)
def tagId := Getter.tag.entry.id
def tag := Value.object tagId

-- Dispatch keeps the local getter. Only its built-in operation consults
-- the slots of the foreign view. No foreign constructor is compared with
-- a local class by address alone.
def active (h : Store) (i : Nat) :=
  match h.node i with
  | some _ => ({} : TypedArrayBrands.Store).callable (.object i)
  | none => false

def applyTag (e : Element) (n : Nat) (h : Store) (i : Nat) (v : V) (args : List V) :
    Option (Outcome Unit V) := do
  guard (i = tagId)
  let o ← TypedArrayBrands.enter (base e n) v args Getter.tag.entry.route
  pure (o.completion,h)

theorem tag_at (e : Element) (n : Nat) :
    TypedArrayBrands.enter (base e n) target [] Getter.tag.entry.route =
      some (.returned (str e.name)) := rfl

theorem tag_any (l : Layout) (cap : Capacity) :
    TypedArrayBrands.call (l.store cap) tag target [] = some (.returned (str l.kind.name)) := by
  rw [tag,tagId,invoke_route Getter.tag.located]
  rfl

structure Reused (h : Store) (n : Nat) (c : Ctor) : Prop where
  current : SmTypedShell.Bound c
  foreign : TypedArrayIndexRealm.Bound c.element
  ready : TypedArraySetup.Built (.direct n) c.element .passthrough
  length : ((config c.element n).record (live c.element n)).length = some n
  direct : TypedArrayBrands.call (base c.element n) tag target [] =
    some (.returned (str c.element.name))
  call : FunctionDispatch.run active SmTypedShell.raw (applyTag c.element n) h target (.call [])
    tag = some (.normal (str c.element.name),h)
  compare : HarnessSelf.equal (str c.element.name) (str c.binding) = true

theorem reuse {i h n} (chosen : Selected (.proto .tag) i h)
    (small : n ≤ 4096) (c : Ctor) : Reused h n c := by
  have ok := SmTypedSet.built c.element small
  refine ⟨SmTypedShell.bound c,TypedArrayIndexRealm.bound _,ok.made,ok.available,
    tag_any (config c.element n) (live c.element n),?_,(HarnessSelf.same_iff ..).mpr rfl⟩
  have hit := chosen.fresh.preserves (entries (.proto .tag)).2.1
  have enabled : active h tagId = true := by
    change h.node tagId = _ at hit
    rw [active,hit];rfl
  unfold tag
  rw [FunctionDispatch.run,enabled]
  rfl

def Across (n : Nat) :=
  Roots .int8 ∧ Integrity.Holds .frozen (SmTypedShell.frozen .any) ∧
  ∃ i t, Selected (.proto .tag) i t ∧ SmTypedShell.Loop .any
    (fun c a b => Reused t n c ∧ b = a+1) (0 : Nat) 20

theorem across {n : Nat} (small : n ≤ 4096) : Across n := by
  obtain ⟨i,t,get⟩ := selected (.proto .tag)
  have all : ∀ xs : List Ctor, ∀ k : Nat, Visits
      (fun c a b => Reused t n c ∧ b = a+1) xs k (k + xs.length) := by
    intro xs
    induction xs with
    | nil => exact fun _ => .done
    | cons c xs ih =>
      intro k
      rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
      exact .more ⟨reuse get small c,rfl⟩ (ih _)
  exact ⟨roots _,SmTypedShell.readonly _,i,t,get,SmTypedShell.loop_iff.mpr (all _ 0)⟩

end JsProof.Test262.SmTypedAccessor
