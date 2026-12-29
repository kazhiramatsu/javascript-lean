import Test262BufferWindowSteps

/-!
Compile complete Script bodies to operations. Fixed expected species labels remain explicit. Record both the source's assertions and the sequence of conversions and resizes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferWindow
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Objects.Buffers.Move
open JsProof.Objects.DataViews
open JsProof.Objects.Buffers.Lock.Window

structure Change where
  original : Nat
  maximum : Nat
  first : Nat
  last : Nat
  fromEnd : Nat
  toEnd : Nat
  expected : List Nat
  observed : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

structure Again where
  tooShort : Nat
  detachSize : Nat
  endValue : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Program where
  | species (size start stop : Nat)
  | modify (size cap : Nat) (expected : List Nat) (replacement shrunk : Nat)
  | detach (before : Bool) (size start stop : Nat)
  | change (c : Change) (again : Option Again)
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.init : Program → Init
  | .species n .. | .detach _ n .. => ⟨n,none,false⟩
  | .modify n cap .. => ⟨n,some cap,true⟩
  | .change c _ => ⟨c.original,some c.maximum,true⟩

def Program.helper : Program → Bool
  | .species .. | .change _ none => false
  | _ => true

def moving (n magnitude : Nat) := Input.hook [.resize n] (Number.ofNat magnitude).negate

def Program.operations : Program → List Op
  | .species _ a z =>
    [.custom .absent [] (GeneratorMeta.ascii "Symbol.species(8)"),
     .custom (.hooks (Custom.argument a z)) [0,1] (GeneratorMeta.ascii "Symbol.species(1)")]
  | .modify _ _ bytes replacement shrunk =>
    [.call .omitted .omitted .result,.compare bytes,
     .write replacement,.compare bytes,.compare bytes,
     .alter (.resize shrunk),.compare bytes,.compare bytes,
     .alter .detach,.compare bytes,.compare bytes,.log [.resize shrunk,.detach]]
  | .detach before _ a z =>
    let x := Input.hook [.start] (.ofNat a)
    if before then
      [.alter .detach,.call x (.hook [.stop] (.ofNat z)) .detached,.log [.detach]]
    else
      [.method,.call x (.hook [.detach,.stop] (.ofNat z)) .detached,.log [.start,.detach,.stop]]
  | .change c again =>
    let x := moving c.first c.fromEnd
    let y := moving c.last c.toEnd
    let initial : List Op := [.call x y .result,.compare c.expected,.size c.observed]
    let history : List Mark := [.resize c.first,.resize c.last]
    match again with
    | none => initial ++ [.log history]
    | some r =>
      initial ++ [.alter (.resize c.original),
        .call x (moving r.tooShort c.toEnd) .range,
        .alter (.resize c.original),
        .call (.plain (.ofNat 0)) (.hook [.resize r.detachSize,.detach] (.ofNat r.endValue))
          .detached,
        .log (history ++ [.resize c.original,.resize c.first,.resize r.tooShort,
          .resize c.original,.resize r.detachSize,.detach])]

def run (_strict : Bool) (p : Program) : Option Machine :=
  (begin p.init).bind fun m => execute m p.operations

def Runs (_strict : Bool) (p : Program) (m : Machine) : Prop :=
  ∃ initial, Started p.init initial ∧ Steps initial p.operations m

theorem run_iff {mode p m} : run mode p = some m ↔ Runs mode p m := by
  constructor
  · intro ok
    obtain ⟨initial,made,hit⟩ := GeneratorMeta.unpack ok
    exact ⟨initial,begin_iff.mp made,execute_iff.mp hit⟩
  · rintro ⟨initial,made,hit⟩
    exact GeneratorMeta.repack (begin_iff.mpr made) (execute_iff.mpr hit)

theorem Runs.uniform {mode p m} (ok : Runs mode p m) (other : Bool) : Runs other p m := ok

theorem Runs.unique {mode p m n} (ok : Runs mode p m) (also : Runs mode p n) : m = n :=
  Option.some.inj ((run_iff.mpr ok).symm.trans (run_iff.mpr also))

end JsProof.Test262.BufferWindow
