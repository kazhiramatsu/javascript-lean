import Test262CallCaptureLaws

/-!
The name slot survives instantiation. A var without an initializer gets an independent undefined cell instead of observing the function object. The captured closure also sees any value subsequently written into the same binding. Probe observations depend only on those bindings and their order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallCapture
open Values (Text)
open GeneratorMeta (V key ascii num unpack repack)
open Objects.Compound
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open EvalCells (Scope Store root top readValue read_iff_value)

set_option maxHeartbeats 1200000

theorem shadows (strict : Bool) (outer : Text) (d : Declaration) :
    let t := run strict true outer d
    ∃ f, t.store.script.globals.own (key "func") = some (.data (.object f) true true false) ∧
      t.store.script.functions.role f = .ordinary ∧
      EvalCells.fetch ⟨0,"n"⟩ t.store.memory = some ⟨.object f,false⟩ ∧
      t.enclosed.origin ≠ .frame 0 ∧
      EvalCells.fetch ⟨owner strict d,"n"⟩ t.store.memory = some ⟨d.value,false⟩ := by
  cases d with
  | lexical s => cases strict <;> exact ⟨_,rfl,rfl,rfl,(by intro h; cases h),rfl⟩
  | «variable» n => cases n <;> cases strict <;> exact ⟨_,rfl,rfl,rfl,(by intro h; cases h),rfl⟩

theorem noInitializer (strict : Bool) (outer : Text) :
    let t := run strict true outer (.variable none)
    t.enclosed.Invoked t.store .undef ∧
    EvalCells.fetch ⟨1,"n"⟩ t.store.memory = some ⟨.undef,false⟩ :=
  ⟨bodyProbe strict true outer (.variable none),rfl⟩

theorem reread (strict named : Bool) (outer : Text) (d : Declaration) (newValue : V) :
    let t := run strict named outer d
    let changed := t.store.reserve (owner strict d) (name named) newValue
    t.enclosed.Invoked changed newValue := by
  dsimp only
  apply Closure.invoked.mpr
  cases d with
  | lexical x => cases strict <;> cases named <;>
      exact ⟨rfl,read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩⟩
  | «variable» x => cases x <;> cases strict <;> cases named <;>
      exact ⟨rfl,read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩⟩

theorem globalReplacement (strict named : Bool) (outer : Text) (d : Declaration) (v : V) :
    let t := run strict named outer d
    let changed := global t.store (name named) v
    t.enclosed.Invoked changed d.value := by
  dsimp only
  apply Closure.invoked.mpr
  cases d with
  | lexical x => cases strict <;> cases named <;>
      exact ⟨rfl,read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩⟩
  | «variable» x => cases x <;> cases strict <;> cases named <;>
      exact ⟨rfl,read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩⟩

theorem outerReplacement (strict : Bool) (outer : Text) (d : Declaration) (v : V) :
    let t := run strict true outer d
    let changed := global t.store "n" v
    ∃ c, t.original = some c ∧ c.Invoked changed v := by
  dsimp only
  refine ⟨_,rfl,Closure.invoked.mpr ⟨?_,?_⟩⟩
  · cases d with
    | lexical s => rfl
    | «variable» s => cases s <;> rfl
  · cases d with
    | lexical s => cases strict <;> exact read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩
    | «variable» s => cases s <;> cases strict <;> exact read_iff_value.mpr ⟨_,Env.resolve_iff.mp rfl,rfl⟩

theorem Closure.returns {c : Closure} {s : Store} {a b : V} (first : c.Invoked s a)
    (second : c.Invoked s b) : a = b :=
  Option.some.inj ((Closure.invoked.mp first).2.symm.trans (Closure.invoked.mp second).2)

def pair (strict : Bool) (p : Program) : Option (V × V) := do
  let t := run strict p.named p.outer p.inner
  match t.original with
  | none =>
    let v ← t.enclosed.read t.store
    pure (v,← readValue t.store top root "x")
  | some c =>
    let v ← c.read t.store
    pure (v,← t.enclosed.read t.store)

def observed (p : Program) :=
  if p.named then (text p.outer,p.inner.value) else (p.inner.value,text p.outer)

theorem pair_eq (strict : Bool) (p : Program) : pair strict p = some (observed p) := by
  cases p with
  | mk named outer d x y =>
    cases named with
    | false =>
      have a := (Closure.invoked.mp (bodyProbe strict false outer d)).2
      exact repack a (repack (laterGlobal strict outer d) rfl)
    | true =>
      obtain ⟨c,id,called,_,_⟩ := globalProbe strict outer d
      have a := (Closure.invoked.mp (bodyProbe strict true outer d)).2
      have b := (Closure.invoked.mp called).2
      cases id
      exact repack b (repack a rfl)

end JsProof.Test262.CallCapture
