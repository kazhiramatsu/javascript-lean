import Test262ShadowCatalogueHeap
import Test262ShadowEffectsArithmetic

/-!
A callable is imported either by evaluating its name or by returning it
from a wrapped factory. The operations consume different fresh identities
but expose the same call effect and no user-defined x property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCatalogue
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

inductive Kind where
  | ordinary | arrow | proxied | promise | generator
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.index : Kind → Nat
  | .ordinary => ProxyForward.targetId
  | .arrow => ProxyForward.contextId
  | .proxied => ProxyForward.innerId
  | .promise => ProxyForward.otherId
  | .generator => ProxyForward.resultId

inductive Native where
  | callable (k : Kind)
  | factory (k : Kind)
  deriving Repr

abbrev F := Fn Native
abbrev V := Val Native
abbrev W := World Store

def target (k : Kind) : F := .closure 1 k.index (.callable k)
def wrapper (i : Nat) (k : Kind) : F := .wrapped 0 i (target k)
def plain (k : Kind) : Datum := ShadowEffects.asNum (if k = .ordinary then 42 else 39)

def noVisibleX (name : String) (arity : Nat) :=
  let obj := ShadowBase.fn name arity
  let external : Objects.Heap Unit := ⟨[{}, {prototype:=some 0},obj],()⟩
  obj.own x = none ∧ Objects.search external 2 x 3 = some none

theorem invisible (name : String) (arity : Nat) : noVisibleX name arity := ⟨rfl,rfl⟩

def invokeProxy (s : W) : Option (End Store V) := do
  let (.normal (.primitive d),h) ← Objects.Proxies.Forward.call machine 1 s.state
    ProxyForward.innerId .undef [] | none
  return (.normal (.data d),{s with state:=h})

def multiply (s : W) (d : Datum) : Option (End Store V) :=
  (ShadowEffects.compute .times d (ShadowEffects.asNum 2)).map (fun x => (.normal (.data x),s))

def run : Executor Native Store := fun _ s _ _ b _ args =>
  match b,args with
  | .factory k,[] => some (.normal (.fn (target k)),s)
  | .callable .ordinary,[] => some (.normal (.data (plain .ordinary)),s)
  | .callable .arrow,[.data d] => multiply s d
  | .callable .proxied,[] => invokeProxy s
  | .callable .promise,[] => some (.normal (.opaque .promise),s)
  | .callable .generator,[] => some (.normal (.opaque .generator),s)
  | _,_ => none

theorem stable : Stable run := fun _ _ _ _ _ _ _ _ _ _ h => h

def outer (s : W) (k : Kind) : F :=
  .wrapped 0 (s.next+1) (.closure 1 s.next (.factory k))

def index (via : Bool) (s : W) := if via then s.next+2 else s.next
def advance (via : Bool) (s : W) : W := ⟨index via s+1,s.state⟩
def fetched (via : Bool) (s : W) (k : Kind) := wrapper (index via s) k

def Imported (via : Bool) (s : W) (k : Kind) :=
  let out := (Completion.normal (.fn (fetched via s k)),advance via s)
  if via then
    Transferred 0 0 s.fresh (.fn (.closure 1 s.next (.factory k)))
      (.normal (.fn (outer s k)),s.fresh.fresh) ∧
      Applies run 2 s.fresh.fresh (outer s k) .undef [] out
  else Transferred 0 0 s (.fn (target k)) out

theorem imported (via : Bool) (s : W) (k : Kind) : Imported via s k := by
  cases via with
  | false => exact .wrapped
  | true => exact ⟨.wrapped,invoke_iff.mp rfl⟩

theorem direct (s : W) (via : Bool) :
    Applies run 2 (advance via s) (fetched via s .ordinary) .undef []
      (.normal (.data (plain .ordinary)),advance via s) :=
  invoke_iff.mp rfl

theorem doubled (s : W) (via : Bool)
    (ok : ShadowEffects.compute .times d (ShadowEffects.asNum 2) = some out) :
    Applies run 2 (advance via s) (fetched via s .arrow) .undef [.data d]
      (.normal (.data out),advance via s) := by
  apply invoke_iff.mp
  change Option.map _ ((ShadowEffects.compute .times d (ShadowEffects.asNum 2)).map _) = some _
  rw [ok];rfl

theorem applied (i : Nat) (via : Bool) :
    let s : W := ⟨i,populated⟩
    Applies run 2 (advance via s) (fetched via s .proxied) .undef []
      (.normal (.data (plain .proxied)),{advance via s with state:=after}) :=
  invoke_iff.mp rfl

theorem objects (s : W) (via : Bool) :
    Applies run 2 (advance via s) (fetched via s .promise) .undef []
      (.thrown 0 .typeError,advance via s) ∧
    Applies run 2 (advance via s) (fetched via s .generator) .undef []
      (.thrown 0 .typeError,advance via s) :=
  ⟨invoke_iff.mp rfl,invoke_iff.mp rfl⟩

end JsProof.Test262.ShadowCatalogue
