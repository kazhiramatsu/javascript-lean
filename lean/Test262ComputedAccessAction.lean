import Test262ComputedAccessSelect

/-!
A successful operation exposes the original receiver allocation, the converted key and the ordinary property rule at that receiver. Each counter increment is confined to the exact safe integer range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedAccess
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open JsProof.Test262.Runtime (Tokens Lexeme)

def act (f : Layout) (h : Store) : Operation → Option Store
  | .get name v => do
    let (self,h) ← receiver f h
    let k ← key name
    let id ← selected f h self k false (.read v)
    pure (push h id (.object self) [])
  | .set name rhs => do
    let (self,h) ← receiver f h
    let k ← key name
    let id ← selected f h self k true .touch
    guard (h.extra.count < 9007199254740991)
    pure (touched h id (.object self) (value rhs))
  | .count n => do
    guard (h.extra.count = n)
    pure h

inductive Step (f : Layout) : Store → Operation → Store → Prop
  | get {id : ObjectId} : receiver f h = some (self,base) → key name = some k →
      Selected f base self k false (.read v) id →
      Step f h (.get name v) (push base id (.object self) [])
  | set {id : ObjectId} : receiver f h = some (self,base) → key name = some k →
      Selected f base self k true .touch id → base.extra.count < 9007199254740991 →
      Step f h (.set name rhs) (touched base id (.object self) (value rhs))
  | count : h.extra.count = n → Step f h (.count n) h

theorem Step.replay {f h op after} (ok : Step f h op after) :
    act f h op = some after := by
  cases ok with
  | get who name found =>
    rw [act,who]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [name,Option.bind_some,selected_iff.mpr found]
    rfl
  | set who name found exactCount =>
    rw [act,who]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [name,Option.bind_some,selected_iff.mpr found,Option.bind_some]
    simp only [guard,exactCount,ite_true]
    rfl
  | count eq =>
    simp only [act,guard,eq,ite_true]
    rfl

theorem act_iff {f h op after} : act f h op = some after ↔ Step f h op after := by
  refine ⟨?_,Step.replay⟩
  intro ok
  cases op with
  | count n =>
    simp only [act,guard] at ok
    split at ok
    · rename_i eq
      cases ok
      exact .count eq
    · cases ok
  | get name v =>
    cases who : receiver f h with
    | none => rw [act,who] at ok; cases ok
    | some pair =>
      obtain ⟨self,base⟩ := pair
      simp only [act,who,Option.bind_eq_bind,Option.bind_some] at ok
      cases conv : key name with
      | none => rw [conv] at ok; cases ok
      | some k =>
        simp only [conv,Option.bind_some] at ok
        cases hit : selected f base self k false (.read v) with
        | none => rw [hit] at ok; cases ok
        | some id =>
          rw [hit] at ok
          cases ok
          exact .get who conv (selected_iff.mp hit)
  | set name rhs =>
    cases who : receiver f h with
    | none => rw [act,who] at ok; cases ok
    | some pair =>
      obtain ⟨self,base⟩ := pair
      simp only [act,who,Option.bind_eq_bind,Option.bind_some] at ok
      cases conv : key name with
      | none => rw [conv] at ok; cases ok
      | some k =>
        simp only [conv,Option.bind_some] at ok
        cases hit : selected f base self k true .touch with
        | none => rw [hit] at ok; cases ok
        | some id =>
          rw [hit,Option.bind_some] at ok
          simp only [guard] at ok
          split at ok
          · rename_i bounded
            cases ok
            exact .set who conv (selected_iff.mp hit) bounded
          · cases ok

theorem Step.getter {f h name v after} (ok : Step f h (.get name v) after) :
    ∃ self base k, receiver f h = some (self,base) ∧ key name = some k ∧
      Objects.Get invoke base self k (.object self) base.nodes.length (.normal (value v),after) := by
  cases ok with
  | get who name chosen => exact ⟨_,_,_,who,name,chosen.getter⟩

theorem Step.setter {f h name rhs after} (ok : Step f h (.set name rhs) after) :
    ∃ self base k, receiver f h = some (self,base) ∧ key name = some k ∧
      Objects.Set invoke base self k (value rhs) (.object self) base.nodes.length (.normal true,after) ∧
      after.extra.count = base.extra.count + 1 ∧ after.nodes = base.nodes := by
  cases ok with
  | set who name chosen _ => exact ⟨_,_,_,who,name,chosen.setter _,rfl,rfl⟩

end JsProof.Test262.ComputedAccess
