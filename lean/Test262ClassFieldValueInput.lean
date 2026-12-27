import Test262ClassFieldValueCall

/-!
Evaluate the field initializer before creating its property. The
only supported eval source is the complete string this.g. It has no
declarations, arguments or intervening statements. Its direct strict
evaluation uses the surrounding field initializer's receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldValue
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)
open FunctionMetadata (ascii)
open Objects.ClassDefinition (Defined)

def concatenate (s : State) (i : ObjectId) (source : String) (tail : Text) :
    Option (V × State) := do
  let .primitive (.text first) ← ObjectBox.read s.heap i (key source) | none
  return (.primitive (.text (first ++ tail)),s)

def Concatenated (s : State) (i : ObjectId) (source : String) (tail : Text)
    (v : V) (t : State) :=
  ∃ first, ObjectBox.read s.heap i (key source) = some (.primitive (.text first)) ∧
    v = .primitive (.text (first ++ tail)) ∧ t = s

def evaluate (s : State) (stat hidden : Bool) (i : ObjectId) (name : String) :
    Input → Option (V × State)
  | .value d => some (.primitive d,s)
  | .function fn => some (spawn s stat hidden i name fn)
  | .concatenate label tail => concatenate s i label tail
  | .evaluated code tail => do
    guard (decide (code = ascii "this.g"))
    concatenate s i "g" tail
  | .invoke fn => call s i fn

def Evaluated (s : State) (stat hidden : Bool) (i : ObjectId) (name : String) :
    Input → V → State → Prop
  | .value d,v,t => v = .primitive d ∧ t = s
  | .function fn,v,t => spawn s stat hidden i name fn = (v,t)
  | .concatenate label tail,v,t => Concatenated s i label tail v t
  | .evaluated code tail,v,t => code = ascii "this.g" ∧ Concatenated s i "g" tail v t
  | .invoke fn,v,t => Called s i fn v t

variable {s t : State} {i : ObjectId} {v : V} {name : String} {stat hidden : Bool}
  {x : Input} {tail code : Text}

theorem concat_iff : concatenate s i name tail = some (v,t) ↔ Concatenated s i name tail v t := by
  constructor
  · intro ok
    obtain ⟨result,read,done⟩ := unpack ok
    cases result with
    | primitive d =>
      cases d <;> cases done
      exact ⟨_,read,rfl,rfl⟩
    | _ => cases done
  · rintro ⟨_,read,rfl,rfl⟩
    exact repack read rfl

theorem evaluate_iff :
    evaluate s stat hidden i name x = some (v,t) ↔ Evaluated s stat hidden i name x v t := by
  cases x with
  | value =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | function => exact ⟨Option.some.inj,congrArg some⟩
  | concatenate => exact concat_iff
  | invoke => exact call_iff
  | evaluated =>
    constructor
    · intro ok
      obtain ⟨_,checked,rest⟩ := unpack ok
      exact ⟨of_decide_eq_true (guarded checked),concat_iff.mp rest⟩
    · rintro ⟨source,more⟩
      rw [evaluate]
      exact repack (by rw [decide_eq_true source];rfl) (concat_iff.mpr more)

theorem direct_eval (ok : Evaluated s stat hidden i name (.evaluated code tail) v t)
    (other : Calls ObjectBox.State) :
    code = ascii "this.g" ∧ t = s ∧ ∃ first,
      Get other s.heap i (key "g") (.object i) s.heap.nodes.length
        (.normal (.primitive (.text first)),s.heap) ∧ v = .primitive (.text (first ++ tail)) := by
  obtain ⟨source,first,read,value,kept⟩ := ok
  exact ⟨source,kept,first,ordinary read other,value⟩

def write (s : State) (hidden : Bool) (i : ObjectId) (name : String) (v : V) : Option State :=
  if hidden then s.insert ⟨i,s.cls.ctor,name⟩ v else definePublic s i name (.fresh v)

def Written (s : State) (hidden : Bool) (i : ObjectId) (name : String) (v : V) (t : State) :=
  if hidden then
    let a : Classes.Address := ⟨i,s.cls.ctor,name⟩
    s.slot a = none ∧ t = {s with privateData := (a,v)::s.privateData}
  else Public s i name (.fresh v) t

theorem write_iff : write s hidden i name v = some t ↔ Written s hidden i name v t := by
  cases hidden
  · exact public_iff
  · exact inserted_iff

theorem Written.visible (ok : Written s false i name v t) (other : Calls ObjectBox.State)
    (fuel : Nat) : Get other t.heap i (key name) (.object i) (fuel+1) (.normal v,t.heap) := by
  obtain ⟨_,defn,rfl⟩ := ok
  exact defn.get other _ _

theorem Written.private_slot (ok : Written s true i name v t) :
    t.heap = s.heap ∧ t.slot ⟨i,s.cls.ctor,name⟩ = some v :=
  let stored := inserted (write_iff.mpr ok)
  ⟨stored.1,stored.2.1⟩
end JsProof.Test262.ClassFieldValue
