import Test262SmTargetCallRead

/-!
Reserve separate cells for the realm projection, the ordinary function, its prototype and the wrapper. Use BoundMetadata for actual length/name acquisition and allocation. The separate dynamic constructor compiles a complete FunctionBody and is never invoked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetCall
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

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

abbrev world := 8
abbrev proto := 9
abbrev function := 10
abbrev bindId := 11
abbrev wrapper := 12

def prototype := FunctionNew.ordinaryPrototype function
def value (x : String) (n : Nat) := FunctionNew.ordinaryFunction x n proto
def start := (SmSuperSpread.initial.allocate {prototype := some 0}).2
def base (x : String) (n : Nat) := (FunctionNew.ordinary start x n).2

def bindRealm (x : String) :=
  let h := ((base x 1).allocate (GeneratorMeta.fn 1 "bind" 1)).2
  h.setNode 1 (FunctionNew.functionParent.put (key "bind") (.data (.object bindId) true false true))

theorem created (x : String) (n : Nat) :
    (base x n).node proto = some prototype ∧
    (base x n).node function = some (value x n) ∧
    (base x n).node world = some {prototype := some 0} :=
  ⟨rfl,rfl,rfl⟩

theorem method (x : String) :
    Get deny (bindRealm x) function (key "bind") (.object function) 2
      (.normal (.object bindId),bindRealm x) ∧ (bindRealm x).node wrapper = none :=
  ⟨get_iff.mpr rfl,rfl⟩

-- The receiver allocation proof only needs the unchanged target
-- prototype. Bound wrapper metadata is checked once at creation.
def Active (h : Store) :=
  ∃ o, h.node function = some o ∧
    o.own (key "prototype") = some (.data (.object proto) true false false)

theorem active (x : String) (n : Nat) : Active (base x n) :=
  ⟨_,(created x n).2.1,rfl⟩

theorem Active.read {h} (active : Active h) :
    Get deny h function (key "prototype") (.object function) 1 (.normal (.object proto),h) := by
  obtain ⟨_,node,own⟩ := active
  exact ⟨_,.own node own,.data⟩

theorem Active.kept {h} (active : Active h) (v : Object) : Active (h.allocate v).2 := by
  obtain ⟨_,node,own⟩ := active
  exact ⟨_,Heap.allocate_preserves node _,own⟩

def body : SmStrictSyntax.Shape Unit := fun _ t => do
  let [] ← finish (← target t) | none
  pure ()

def Dynamic (code : Text) :=
  DynamicFunction.Prepared SmStrictSyntax.identity SmStrictSyntax.identity ()
    [code] (.ok ⟨[],code⟩,()) ∧
  SmStrictSyntax.Decoded body (SmStrictSyntax.block code) ()

def build (x : String) (m : Mode) : Option Store := do
  match m with
  | .direct code =>
    let () ← SmStrictSyntax.analyze body (SmStrictSyntax.block code)
    pure (FunctionNew.ordinary (base x 2) "anonymous" 0).2
  | .bound =>
    let (.normal i,t) ← BoundMetadata.bind deny function 0 (bindRealm x) | none
    guard (i = wrapper)
    pure t

def Built (x : String) (m : Mode) (h : Store) : Prop :=
  match m with
  | .direct code =>
    Dynamic code ∧ h = (FunctionNew.ordinary (base x 2) "anonymous" 0).2
  | .bound =>
    Get deny (bindRealm x) function (key "bind") (.object function) 2
      (.normal (.object bindId),bindRealm x) ∧
    BoundMetadata.Bound deny function 0 (bindRealm x) (.normal wrapper,h)

theorem build_iff {x m h} : build x m = some h ↔ Built x m h := by
  cases m with
  | direct code =>
    constructor
    · intro ok
      obtain ⟨⟨⟩,parsed,done⟩ := unpack ok
      cases done
      exact ⟨⟨SmStrictSyntax.prepared _,SmStrictSyntax.decoded_iff.mp parsed⟩,rfl⟩
    · intro ok
      exact repack (SmStrictSyntax.decoded_iff.mpr ok.1.2) (congrArg some ok.2.symm)
  | bound =>
    constructor
    · intro ok
      obtain ⟨⟨c,t⟩,bound,done⟩ := unpack ok
      cases c with
      | normal i =>
        obtain ⟨_,valid,done⟩ := unpack done
        have eq : i = wrapper := ScopeEval.allowed valid
        cases eq;cases done
        exact ⟨(method x).1,BoundMetadata.bind_iff.mp bound⟩
      | _ => cases done
    · intro ok
      exact repack (BoundMetadata.bind_iff.mpr ok.2) rfl

end JsProof.Test262.SmTargetCall
