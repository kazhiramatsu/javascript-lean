import JModelAsyncMachine
import Test262AsyncFactory
import Test262AsyncIntrinsic

/-!
The ordinary and generator harnesses use the same newTarget probe.
A positive probe allocates a temporary target. The following dynamic
construction starts from that updated heap, retaining its allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncConstructor
open Flow hiding World key
open Flow.Linear AsyncMachine
open Test262
open Test262.GeneratorMeta (World key generatorCtor)

def build (load : World → Option World) (name : String)
    (make : Effect.Step World Nat) : Code World Nat :=
  (AsyncMachine.modify load).bind fun _ =>
  (Plan.action (AsyncIntrinsic.probe name) "constructor probe failed").bind fun yes =>
    insist yes (.action make "unsupported dynamic constructor")

theorem build_iff {load : World → Option World} {name : String}
    {make : Effect.Step World Nat} {s t : World} {id : Nat} :
    Ends (build load name make) s id t ↔
    ∃ h u, load s = some h ∧ AsyncIntrinsic.probe name h = some (true,u) ∧
      make u = some (id,t) := by
  rw [build,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,h,start,rest⟩
    obtain ⟨ok,u,probe,last⟩ := AsyncMachine.bind.mp rest
    obtain ⟨rfl,done⟩ := checked.mp last
    exact ⟨h,u,modify_iff.mp start,action_iff.mp probe,action_iff.mp done⟩
  · rintro ⟨h,u,start,probe,done⟩
    exact ⟨(),h,modify_iff.mpr start,AsyncMachine.bind.mpr
      ⟨true,u,action_iff.mpr probe,checked.mpr ⟨rfl,action_iff.mpr done⟩⟩⟩

def ordinary : Code World Nat :=
  build (fun h => AsyncFactory.literal h "") "AsyncFunction"
    (fun h => AsyncFactory.create h .construct [])

def ordinaryResult (id : Nat) (t : World) : Prop :=
  t.parent id = some (.object AsyncFactory.base) ∧ t.has id (key "prototype") = some false ∧
  (t.role id).constructible = false

theorem ordinary_iff : AsyncFactory.Success .intrinsic ↔
    ∃ id t, Ends ordinary (AsyncFactory.initial .ctor) id t ∧ ordinaryResult id t := by
  constructor
  · rintro ⟨h,u,id,t,start,probe,done,observed⟩
    exact ⟨id,t,build_iff.mpr ⟨h,u,start,probe,done⟩,observed⟩
  · rintro ⟨id,t,run,observed⟩
    obtain ⟨h,u,start,probe,done⟩ := build_iff.mp run
    exact ⟨h,u,id,t,start,probe,done,observed⟩

def bindGenerator (s : World) : Option World := do
  let (fn,t) := s.generator "" {}
  let v ← t.data fn (key "constructor")
  let h ← t.bind AsyncIntrinsic.name v
  guard (h.read AsyncIntrinsic.name = some (.object generatorCtor))
  pure h

theorem binding {h : World} :
    bindGenerator (AsyncMeta.initial .ctor) = some h ↔
    AsyncIntrinsic.bindCtor = some h ∧ h.read AsyncIntrinsic.name = some (.object generatorCtor) := by
  let guardName (t : World) : Option World := do
    guard (t.read AsyncIntrinsic.name = some (.object generatorCtor))
    pure t
  change (AsyncIntrinsic.bindCtor >>= guardName) = some h ↔ _
  generalize AsyncIntrinsic.bindCtor = seed
  cases seed with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | some t =>
    by_cases valid : t.read AsyncIntrinsic.name = some (.object generatorCtor)
    · have good : guardName t = some t := by
        unfold guardName guard
        rw [ite_eq_left valid]
        rfl
      change guardName t = some h ↔ _
      rw [good]
      exact ⟨fun same => by cases same; exact ⟨rfl,valid⟩,And.left⟩
    · have bad : guardName t = none := by
        unfold guardName guard
        rw [ite_eq_right valid]
        rfl
      change guardName t = some h ↔ _
      rw [bad]
      constructor
      · intro eq; cases eq
      · rintro ⟨same,hit⟩; cases same; exact False.elim (valid hit)

def generator : Code World Nat :=
  build bindGenerator AsyncIntrinsic.name AsyncIntrinsic.construct

theorem generator_iff : AsyncIntrinsic.Success ↔
    ∃ id t, Ends generator (AsyncMeta.initial .ctor) id t ∧ AsyncIntrinsic.Result t id := by
  constructor
  · rintro ⟨h,u,id,t,start,ctor,probe,done,observed⟩
    exact ⟨id,t,build_iff.mpr ⟨h,u,binding.mpr ⟨start,ctor⟩,probe,done⟩,observed⟩
  · rintro ⟨id,t,run,observed⟩
    obtain ⟨h,u,start,probe,done⟩ := build_iff.mp run
    exact ⟨h,u,id,t,(binding.mp start).1,(binding.mp start).2,probe,done,observed⟩

theorem file {W Q R : Type} {sys : System W Q R} {w : W} {mode : Bool} {src : String} :
    AsyncIntrinsic.Pass mode src ↔
    Accepted sys w AsyncConstruct.lexAll (AsyncIntrinsic.read AsyncIntrinsic.name)
      mode src (fun _ => ∃ id t,
        Ends (Cell.right.embed generator) (w,AsyncMeta.initial .ctor) id (w,t) ∧
        AsyncIntrinsic.Result t id) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,lex,read,success⟩
    obtain ⟨id,t,run,observed⟩ := generator_iff.mp success
    exact ⟨ts,(),lex,read,id,t,preserved.mpr ⟨rfl,run⟩,observed⟩
  · rintro ⟨ts,⟨⟩,lex,read,id,t,run,observed⟩
    exact ⟨ts,lex,read,generator_iff.mpr ⟨id,t,(preserved.mp run).2,observed⟩⟩

end JsProof.JSCert.Registered.AsyncConstructor
