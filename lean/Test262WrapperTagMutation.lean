import Test262WrapperTagConversion

set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperTag
open Objects
open BoxedBrand (World Reads link)
open WrapperInheritance (Wrapper initial create Made home)
open PrimitiveHome (key)

inductive Edit where
  | erase | replace
  deriving Repr, Lean.ToExpr

def spelling := key "toString"

def after (w : Wrapper) (edit : Edit) : World :=
  let o := home w
  initial.setNode w.proto (match edit with
    | .erase => o.erase spelling
    | .replace => o.put spelling (link 6))

def Mutated (w : Wrapper) (edit : Edit) : Prop :=
  match edit with
  | .erase =>
    Deletion.Removed initial w.proto spelling (.normal true,after w .erase) ∧
      ∀ strict, Deletion.enforce strict (.normal true,after w .erase) =
        (.normal true,after w .erase)
  | .replace =>
    Reads initial 0 "toString" 6 ∧
    ∀ call, Objects.Set call initial w.proto spelling (.object 6) (.object w.proto)
      1 (.normal true,after w .replace)

theorem mutated (w : Wrapper) (edit : Edit) : Mutated w edit := by
  cases w <;> cases edit with
  | erase => exact ⟨Deletion.remove_iff.mp rfl,fun _ => rfl⟩
  | replace => exact ⟨object_method,fun _ => set_iff.mpr rfl⟩

theorem unchanged (w : Wrapper) (e : Edit) :
    (after w e).extra.slots = initial.extra.slots ∧
    BoxedBrand.ThisValue w.family (after w e).extra.slots (.object w.proto) w.family.zero ∧
    (after w e).node w.ctor = initial.node w.ctor ∧
    (after w e).node 0 = initial.node 0 := by
  cases w <;> cases e <;> exact ⟨rfl,BoxedBrand.prototype_slot _,rfl,rfl⟩

def Resolved (w : Wrapper) (edit : Edit) :=
  Mutated w edit ∧ Reads (after w edit) w.proto "toString" 6 2 ∧
    Tagged w (after w edit) w.proto

theorem resolved (w : Wrapper) (edit : Edit) : Resolved w edit := by
  refine ⟨mutated _ _,?_⟩
  cases w <;> cases edit <;> exact ⟨fun _ => get_iff.mpr rfl,Tagging.sound rfl,rfl⟩

def NewReceiver (w : Wrapper) (n : Option Nat) :=
  let h := after w .erase
  Mutated w .erase ∧ Reads h w.ctor "prototype" w.proto ∧
  ∃ i t, create h w (w.input n) = (i,t) ∧ Made h w (w.input n) i t ∧
    Reads t i "toString" 6 3 ∧ Tagged w t i

theorem fresh_receiver (w : Wrapper) (n : Option Nat) : NewReceiver w n := by
  let h := after w .erase
  refine ⟨mutated _ _,?_,(create h w (w.input n)).1,(create h w (w.input n)).2,
    rfl,WrapperInheritance.created h _ _ (by cases w <;> rfl),?_⟩
  · cases w <;> exact fun _ => get_iff.mpr rfl
  · cases w <;> exact ⟨fun _ => get_iff.mpr rfl,Tagging.sound rfl,rfl⟩

def Borrowed (w : Wrapper) (n : Option Nat) :=
  let t := (create initial w (w.input n)).2
  WrapperInheritance.Direct w n ∧ Reads t 0 "toString" 6 ∧ Tagged w t w.proto

theorem borrowed (w : Wrapper) (n : Option Nat) : Borrowed w n := by
  refine ⟨WrapperInheritance.direct _ _,?_,kept_tag w n⟩
  exact fun _ => get_iff.mpr rfl

end JsProof.Test262.WrapperTag
