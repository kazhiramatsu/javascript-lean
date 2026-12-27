import Test262ClassFieldTrapReflect

/-!
Replay the handler's push statements and attribute checks in source
order. Each get of descriptor.value and each push sees the heap left
by the preceding step. A failed inner assertion blocks a positive log
result and is not an accepted user exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

open Objects.Properties (Fields)

structure Args where
  target : ObjectId
  k : Key
  descriptor : ObjectId

def Args.key (a : Args) : V :=
  match a.k with
  | .string s => .primitive (.text s)
  | .symbol i => .symbol i

def Args.eval (a : Args) (h : World) : Action → Option V
  | .target => some (.object a.target)
  | .key => some a.key
  | .value => ObjectBox.read h a.descriptor (GeneratorMeta.key "value")

def push (a : Args) (h : World) : List Action → Option World
  | [] => some h
  | x::xs => do
    let v ← a.eval h x
    push a (← ObjectBox.push h "arr" v) xs

inductive Pushed (a : Args) : World → List Action → World → Prop where
  | nil {h} : Pushed a h [] h
  | cons {h t u x xs v} :
      a.eval h x = some v → ObjectBox.push h "arr" v = some t →
      Pushed a t xs u → Pushed a h (x::xs) u

abbrev test (h : World) (i : ObjectId) (name : String) (b : Bool) :=
  ObjectBox.read h i (key name) = some (flag b)

def Log.run (body : Log) (h : World) (a : Args) (fields : Fields) :
    Option (Outcome State Bool) := do
  let t ← push a h body.actions
  guard (decide (ObjectBox.read t a.descriptor (key "enumerable") = some (flag body.enumerable)))
  guard (decide (ObjectBox.read t a.descriptor (key "configurable") = some (flag body.configurable)))
  guard (decide (ObjectBox.read t a.descriptor (key "writable") = some (flag body.writable)))
  reflect t a.target a.k fields a.descriptor

def Logged (body : Log) (h : World) (a : Args) (fields : Fields) (ok : Bool) (t : World) :=
  ∃ u, Pushed a h body.actions u ∧ test u a.descriptor "enumerable" body.enumerable ∧
    test u a.descriptor "configurable" body.configurable ∧
    test u a.descriptor "writable" body.writable ∧
    Reflected u a.target a.k fields a.descriptor ok t

variable {h t : World} {a : Args} {xs : List Action} {body : Log} {fields : Fields} {ok : Bool}

theorem push_iff : push a h xs = some t ↔ Pushed a h xs t := by
  constructor
  · intro ran
    induction xs generalizing h with
    | nil => cases ran;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,arg,ran⟩ := unpack ran
      obtain ⟨_,added,rest⟩ := unpack ran
      exact .cons arg added (ih rest)
  · intro ran
    induction ran with
    | nil => rfl
    | cons arg added _ ih => exact repack arg (repack added ih)

theorem log_iff : body.run h a fields = some (.normal ok,t) ↔ Logged body h a fields ok t := by
  constructor
  · intro ran
    obtain ⟨_,pushed,ran⟩ := unpack ran
    obtain ⟨_,e,ran⟩ := unpack ran
    obtain ⟨_,c,ran⟩ := unpack ran
    obtain ⟨_,w,ran⟩ := unpack ran
    exact ⟨_,push_iff.mp pushed,of_decide_eq_true (guarded e),of_decide_eq_true (guarded c),
      of_decide_eq_true (guarded w),reflect_iff.mp ran⟩
  · rintro ⟨_,pushed,e,c,w,reflects⟩
    unfold test at e c w
    exact repack (push_iff.mpr pushed) (repack (x := ()) (by rw [decide_eq_true e];rfl)
      (repack (x := ()) (by rw [decide_eq_true c];rfl)
        (repack (x := ()) (by rw [decide_eq_true w];rfl) (reflect_iff.mpr reflects))))
end JsProof.Test262.ClassFieldTrap
