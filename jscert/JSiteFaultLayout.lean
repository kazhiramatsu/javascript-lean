import JSiteCallerExamples

/-! An initial object on which a fresh property definition with Throw=false
is rejected. Slot sorting cannot change either of the two default methods. -/
namespace JsProof.JSCert.Typed.FaultCollision
open Concrete Total Total.Heap Objects
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option backward.match.sparseCases false
set_option Elab.async false

def target : Object := {prototype:=some 16, properties := [
  (.string [108,101,110,103,116,104],.data (.primitive (.number (.ofNat 0))) false false false)]}

def sealedTarget : Object := {target with extensible:=false}

def plain (x : T) : Prop :=
  ∃ m, x = record target (text "Function") m ∧ UniqueKeys m ∧
    atom "object_get_own_prop_" ∉ m.args.map first ∧
    atom "object_define_own_prop_" ∉ m.args.map first

theorem preserve {x : T} (h : plain x) (k : String) (v : T)
    (g : k ≠ "object_get_own_prop_") (d : k ≠ "object_define_own_prop_") :
    plain (setSlot x k v) := by
  obtain ⟨m,rfl,u,missG,missD⟩ := h
  obtain ⟨m',eq,u',sub,_⟩ := slot_update u target (text "Function") k v
  have keep {l : String} (ne : k ≠ l) (miss : atom l ∉ m.args.map first) :
      atom l ∉ m'.args.map first := by
    intro hit
    obtain ⟨a,mem,eq⟩ := List.mem_map.mp hit
    rcases sub a mem with rfl|old
    · change atom k = atom l at eq
      exact ne (T.node.inj eq).1
    · exact miss (List.mem_map.mpr ⟨a,old,eq⟩)
  exact ⟨m',eq,u',keep g missG,keep d missD⟩

def seed : T :=
  builtin (pre "prealloc_function_proto") (text "Function") [("length",num (.ofNat 0),false)]

def populated : T :=
  setSlots (nativeFn (pre "prealloc_throw_type_error") false seed)
    [("object_scope_",present rootLex),("object_formal_parameters_",present nilV)]

theorem layout :
    ∃ m, getObj initial (loc 73) = record sealedTarget (text "Function") m ∧
    atom "object_get_own_prop_" ∉ m.args.map first ∧
    atom "object_define_own_prop_" ∉ m.args.map first := by
  have obj : getObj initial (loc 73) = modify populated (fun x => {x with extensible := false}) := rfl
  have start : plain seed :=
    ⟨nilV,rfl,List.nodup_nil,List.not_mem_nil,List.not_mem_nil⟩
  have built : plain populated := by
    unfold populated nativeFn setSlots
    simp only [List.foldl_cons,List.foldl_nil]
    repeat' apply preserve
    all_goals first | exact start | decide
  obtain ⟨m,eq,_,g,d⟩ := built
  rw [obj,eq]
  exact ⟨m,rfl,g,d⟩

end JsProof.JSCert.Typed.FaultCollision
