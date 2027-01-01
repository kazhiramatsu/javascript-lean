import FlowClassLinked
import FlowLinearIsolate
import Test262YieldSpreadOwner

/-! Closure creation allocates distinct object, method and getter
    identities. Publishing a getter does not define the private
    method name on the public object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)
open Classes.Linked (make defineAt link define_effect link_effect)

def methodAt (owner : ObjectId) (name : String) (enumerable : Bool) : Code Store Binding :=
  (make {}).bind fun fn =>
  (defineAt owner name (.data (.object fn) true enumerable true)).bind fun _ =>
    .done ⟨.property owner name,fn⟩

def privateAt (owner : ClassHome) (label : String) (inst : Option String)
    (layout : Classes.Layout) : Code Store Binding :=
  let target := if owner.isStatic then layout.ctor else layout.proto
  (make {}).bind fun fn =>
  (make {}).bind fun getter =>
  (defineAt target owner.method (.accessor (some getter) none false true)).bind fun _ =>
    let receiver := if owner.isStatic then .done layout.ctor else
      make {prototype := some layout.proto}
    receiver.bind fun self =>
      let hidden : Hidden := ⟨owner,inst,label,layout.ctor,layout.proto,self,getter⟩
      .read fun h =>
        match Classes.install h hidden.address (.method fn) with
        | (.normal (),t) => .write t (.done ⟨.hidden hidden,fn⟩)
        | _ => .blocked "private installation failed"

def install : Home → Code Store Binding
  | .plain _ (.method key) => (make {}).bind fun o => methodAt o key true
  | .plain _ _ => (make {}).bind fun fn => .done ⟨.direct,fn⟩
  | .extracted owner _ =>
    (link none).bind fun layout =>
      methodAt (if owner.isStatic then layout.ctor else layout.proto) owner.method false
  | .hidden owner label inst =>
    insist (owner.isStatic == inst.isNone) <|
      (link none).bind (privateAt owner label inst)

theorem install_effect (home h) :
    effect (install home) h = Home.install h home := by
  cases home with
  | plain name origin =>
    cases origin with
    | method k =>
      rw [install,Home.install,sequence,make,Flow.Linear.emit_effect]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [methodAt,sequence,make,Flow.Linear.emit_effect]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,define_effect]
      unfold Objects.Descriptor.fresh
      generalize Classes.define _ _ k _ = placed
      cases placed <;> rfl
    | _ => rfl
  | extracted owner name =>
    rw [install,Home.install,sequence,link_effect]
    cases Classes.links h none with
    | none => rfl
    | some r =>
      rcases r with ⟨layout,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [methodAt,sequence,make,Flow.Linear.emit_effect]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,define_effect]
      generalize Classes.define _ _ owner.method _ = placed
      cases placed <;> rfl
  | hidden owner label inst =>
    rw [install,Home.install]
    cases (owner.isStatic == inst.isNone)
    · rfl
    change effect (Flow.Plan.bind _ _) h = _
    rw [sequence,link_effect]
    cases Classes.links h none with
    | none => rfl
    | some r =>
      rcases r with ⟨layout,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some,guard,ite_true]
      unfold privateAt
      dsimp only
      rw [sequence,make,Flow.Linear.emit_effect]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,make,Flow.Linear.emit_effect]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,define_effect]
      generalize Classes.define _ _ owner.method _ = placed
      cases placed with
      | none => rfl
      | some u =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
        rw [ite_eq_left rfl]
        dsimp only [pure,Option.bind_some]
        cases owner.isStatic
        · rw [ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true)]
          dsimp only [emit,Flow.Plan.bind,effect]
          generalize Classes.install _ _ _ = result
          rcases result with ⟨_|_|_,_⟩ <;> rfl
        · rw [ite_eq_left rfl,ite_eq_left rfl]
          dsimp only [Flow.Plan.bind,effect]
          generalize Classes.install _ _ _ = result
          rcases result with ⟨_|_|_,_⟩ <;> rfl

end JsProof.Test262.YieldSpread.YieldFlow
